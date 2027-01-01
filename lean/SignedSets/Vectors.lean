import SignedSets.Statement

/-!
# Signed sets as pairs (support, set of minuses)
-/
open Finset Matrix
namespace SignedSets
variable {n : ℕ}

/-- The vector with support `T` and minuses at `X`. -/
def vec (T X : Finset (Fin n)) : Fin n → ℤ := fun i => if i ∈ X then -1 else if i ∈ T then 1 else 0

/-- The support of a vector. -/
def pos (v : Fin n → ℤ) : Finset (Fin n) := {i | v i ≠ 0}

/-- The positions of the minuses. -/
def neg (v : Fin n → ℤ) : Finset (Fin n) := {i | v i = -1}

theorem neg_subset_pos (v : Fin n → ℤ) : neg v ⊆ pos v := by
  intro i hi
  simp only [neg, pos, mem_filter, mem_univ, true_and] at hi ⊢
  rw [hi]; norm_num

theorem pos_vec {T X : Finset (Fin n)} (h : X ⊆ T) : pos (vec T X) = T := by
  ext i
  have := @h i
  rw [pos, mem_filter]
  by_cases h1 : i ∈ X <;> by_cases h2 : i ∈ T <;> simp_all [vec]

theorem neg_vec (T X : Finset (Fin n)) : neg (vec T X) = X := by
  ext i
  by_cases h1 : i ∈ X <;> by_cases h2 : i ∈ T <;> simp [neg, vec, h1, h2]

theorem vec_pos_neg {v : Fin n → ℤ} (h : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) :
    vec (pos v) (neg v) = v := by
  funext i
  rcases h i with h | h | h <;> simp [vec, pos, neg, h]

theorem vec_inj {T X T' X' : Finset (Fin n)} (h : X ⊆ T) (h' : X' ⊆ T')
    (e : vec T X = vec T' X') : T = T' ∧ X = X' :=
  ⟨by rw [← pos_vec h, e, pos_vec h'], by rw [← neg_vec T X, e, neg_vec]⟩

theorem vec_entries (T X : Finset (Fin n)) (i : Fin n) :
    vec T X i = -1 ∨ vec T X i = 0 ∨ vec T X i = 1 := by
  unfold vec; split_ifs <;> simp

theorem isSigned_vec {k : ℕ} {T X : Finset (Fin n)} (h : X ⊆ T) (hT : #T = k) :
    IsSigned k (vec T X) := ⟨vec_entries T X, by
  have := pos_vec h
  unfold pos at this
  rw [this, hT]⟩

theorem card_plus {v : Fin n → ℤ} (h : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) :
    #{i | v i = 1} + #(neg v) = #(pos v) := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    rcases h i with h | h | h <;> simp [neg, pos, h]
  · rw [disjoint_left]
    intro i h1 h2
    simp only [neg, mem_filter, mem_univ, true_and] at h1 h2
    omega

/-- The common positions with different signs. -/
def diff (T X T' X' : Finset (Fin n)) : Finset (Fin n) := {i ∈ T ∩ T' | ¬ (i ∈ X ↔ i ∈ X')}

/-- With `s` common positions and `r` different signs the scalar product is `s - 2r`. -/
theorem dot_vec {T X T' X' : Finset (Fin n)} (h : X ⊆ T) (h' : X' ⊆ T') :
    vec T X ⬝ᵥ vec T' X' = #(T ∩ T') - 2 * #(diff T X T' X') := by
  have h1 : ∀ i, vec T X i * vec T' X' i
      = (if i ∈ T ∩ T' then 1 else 0) - 2 * (if i ∈ diff T X T' X' then 1 else 0) := by
    intro i
    have a := @h i
    have b := @h' i
    by_cases h1 : i ∈ X <;> by_cases h2 : i ∈ T <;> by_cases h3 : i ∈ X' <;>
      by_cases h4 : i ∈ T' <;> simp_all [vec, diff]
  unfold dotProduct
  rw [sum_congr rfl fun i _ => h1 i, sum_sub_distrib, ← mul_sum, sum_boole, sum_boole,
    filter_mem_eq_inter, filter_mem_eq_inter, univ_inter, univ_inter]

theorem diff_subset (T X T' X' : Finset (Fin n)) : diff T X T' X' ⊆ T ∩ T' := filter_subset _ _

theorem diff_subset_union (T X T' X' : Finset (Fin n)) : diff T X T' X' ⊆ X ∪ X' := by
  intro i hi
  have := (mem_filter.1 hi).2
  rw [mem_union]; tauto

/-- No product is smaller than minus the number of minuses of both together. -/
theorem dot_ge {T X T' X' : Finset (Fin n)} (h : X ⊆ T) (h' : X' ⊆ T') :
    -((#X + #X' : ℕ) : ℤ) ≤ vec T X ⬝ᵥ vec T' X' := by
  rw [dot_vec h h']
  have h1 := card_le_card (diff_subset T X T' X')
  have h2 := (card_le_card (diff_subset_union T X T' X')).trans (card_union_le _ _)
  omega

theorem dot_self_nonneg (v : Fin n → ℤ) : 0 ≤ v ⬝ᵥ v :=
  sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- The signed `k`-sets as a finite set. -/
def allSigned (n k : ℕ) : Finset (Fin n → ℤ) :=
  ((univ.powersetCard k).sigma fun T => T.powerset).image fun p => vec p.1 p.2

theorem mem_allSigned {k : ℕ} {v : Fin n → ℤ} (h : IsSigned k v) : v ∈ allSigned n k :=
  mem_image.2 ⟨⟨pos v, neg v⟩, by
    simp only [mem_sigma, mem_powersetCard, mem_powerset]
    exact ⟨⟨subset_univ _, h.2⟩, neg_subset_pos v⟩, vec_pos_neg h.1⟩

/-- A family of pairs, as a family of vectors. -/
def famOf (k : ℕ) (G : Finset (Fin n) → Finset (Finset (Fin n))) : Finset (Fin n → ℤ) :=
  ((univ.powersetCard k).sigma G).image fun p => vec p.1 p.2

theorem mem_famOf {k : ℕ} {G : Finset (Fin n) → Finset (Finset (Fin n))} {v : Fin n → ℤ} :
    v ∈ famOf k G ↔ ∃ T X, #T = k ∧ X ∈ G T ∧ vec T X = v := by
  simp only [famOf, mem_image, mem_sigma, mem_powersetCard, subset_univ, true_and, Sigma.exists]
  constructor
  · rintro ⟨T, X, ⟨h1, h2⟩, h3⟩; exact ⟨T, X, h1, h2, h3⟩
  · rintro ⟨T, X, h1, h2, h3⟩; exact ⟨T, X, ⟨h1, h2⟩, h3⟩

theorem card_famOf {k : ℕ} {G : Finset (Fin n) → Finset (Finset (Fin n))}
    (hsub : ∀ T, ∀ X ∈ G T, X ⊆ T) : #(famOf k G) = ∑ T ∈ univ.powersetCard k, #(G T) := by
  rw [famOf, card_image_of_injOn, card_sigma]
  rintro ⟨T, X⟩ h ⟨T', X'⟩ h' e
  simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at h h'
  obtain ⟨rfl, rfl⟩ := vec_inj (hsub _ _ h.2) (hsub _ _ h'.2) e
  rfl

/-- The sets of minuses that a family of vectors has on the support `T`. -/
def patterns (F : Finset (Fin n → ℤ)) (T : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  T.powerset.filter fun X => vec T X ∈ F

theorem patterns_sub (F : Finset (Fin n → ℤ)) : ∀ T, ∀ X ∈ patterns F T, X ⊆ T :=
  fun _ _ h => mem_powerset.1 (mem_filter.1 h).1

theorem famOf_patterns {k : ℕ} {F : Finset (Fin n → ℤ)} (hF : ∀ v ∈ F, IsSigned k v) :
    famOf k (patterns F) = F := by
  ext v
  rw [mem_famOf]
  constructor
  · rintro ⟨T, X, _, h, rfl⟩; exact (mem_filter.1 h).2
  · intro h
    refine ⟨pos v, neg v, (hF v h).2, mem_filter.2 ⟨mem_powerset.2 (neg_subset_pos v), ?_⟩,
      vec_pos_neg (hF v h).1⟩
    rwa [vec_pos_neg (hF v h).1]

end SignedSets
