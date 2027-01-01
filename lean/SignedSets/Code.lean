import SignedSets.Count

/-!
# The Reed-Solomon code, and the average over all renamings of the positions

Section 5 of `PROOF.md`.
-/
open Finset
namespace SignedSets
variable {α : Type*} [DecidableEq α]

/-- The support that belongs to a word `w`. -/
def supp {F : Type*} {k : ℕ} (e : Fin k × F ↪ α) (w : Fin k → F) : Finset α :=
  univ.image fun j => e (j, w j)

theorem mem_supp {F : Type*} {k : ℕ} (e : Fin k × F ↪ α) (w : Fin k → F) (j : Fin k) (x : F) :
    e (j, x) ∈ supp e w ↔ w j = x := by
  simp only [supp, mem_image, mem_univ, true_and, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, rfl, h⟩; exact h
  · intro h; exact ⟨j, rfl, h⟩

theorem supp_injective {F : Type*} {k : ℕ} (e : Fin k × F ↪ α) :
    Function.Injective (supp e) := by
  intro w w' h
  funext j
  have : e (j, w' j) ∈ supp e w := by rw [h, mem_supp]
  exact (mem_supp e w j _).1 this

theorem card_places {F : Type*} {k : ℕ} (e : Fin k × F ↪ α) (w : Fin k → F) (P : Finset (Fin k)) :
    #(P.image fun j => e (j, w j)) = #P :=
  card_image_of_injective _ fun _ _ h => (Prod.mk.inj (e.injective h)).1

/-- The code: a system of supports exists if there are at least `k * 2 ^ (2 * k + 1)` positions. -/
theorem exists_system [Fintype α] {k D : ℕ} (hDk : D < k)
    (hn : k * 2 ^ (2 * k + 1) ≤ Fintype.card α) :
    ∃ 𝒞 : Finset (Finset α), 𝒞.Nonempty ∧ System k D 𝒞 := by
  classical
  let F := GaloisField 2 (2 * k + 1)
  have : Finite F := inferInstance
  have : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = 2 ^ (2 * k + 1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 _ (by omega)
  have h4 : 4 ^ k + 1 ≤ 2 ^ (2 * k + 1) := by
    have : (4 : ℕ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
    rw [pow_succ, ← this]
    have : 0 < 4 ^ k := by positivity
    omega
  obtain ⟨e⟩ : Nonempty (Fin k × F ↪ α) :=
    Function.Embedding.nonempty_of_card_le (by simpa [hF] using hn)
  obtain ⟨a⟩ : Nonempty (Fin k ↪ F) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, hF]
    have : k < 2 ^ k := Nat.lt_two_pow_self
    exact this.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  let W : Finset (Fin k → F) := univ.filter fun w =>
    ∃ p : Polynomial F, p.natDegree ≤ D ∧ ∀ j, w j = p.eval (a j)
  -- two different words agree at no more than `D` places
  have hagree : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → #(univ.filter fun j => w j = w' j) ≤ D := by
    intro w hw w' hw' hne
    obtain ⟨p, hp, h1⟩ := (mem_filter.1 hw).2
    obtain ⟨p', hp', h2⟩ := (mem_filter.1 hw').2
    by_contra hcon
    push Not at hcon
    have hz : p - p' = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (p - p')
        ((univ.filter fun j => w j = w' j).map a)
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
        rw [Polynomial.eval_sub, ← h1, ← h2, (mem_filter.1 hj).2, sub_self]
      · rw [card_map]
        exact (Polynomial.natDegree_sub_le_of_le hp hp').trans_lt (by simpa using hcon)
    apply hne
    funext j
    rw [h1, h2, sub_eq_zero.1 hz]
  refine ⟨W.image (supp e), ?_, ?_, ?_, ?_⟩
  · exact ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ (fun _ => 0), 0, by simp, by simp⟩)⟩
  · intro T hT
    obtain ⟨w, _, rfl⟩ := mem_image.1 hT
    rw [supp, card_places, card_univ, Fintype.card_fin]
  · intro T hT T' hT' hne
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hT
    obtain ⟨w', hw', rfl⟩ := mem_image.1 hT'
    refine le_trans ?_ (hagree w hw w' hw' fun h => hne (by rw [h]))
    rw [← card_places e w]
    apply card_le_card
    intro x hx
    obtain ⟨h1, h2⟩ := mem_inter.1 hx
    obtain ⟨j, _, rfl⟩ := mem_image.1 h1
    exact mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, ((mem_supp e w' j _).1 h2).symm⟩, rfl⟩
  · intro T hT S hS hc
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hT
    obtain ⟨p, hp, h1⟩ := (mem_filter.1 hw).2
    set P := univ.filter fun j => e (j, w j) ∈ S with hP
    have hSP : S = P.image fun j => e (j, w j) := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, _, rfl⟩ := mem_image.1 (hS hx)
        exact mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩
      · intro hx
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
        exact (mem_filter.1 hj).2
    have hPc : #P = D := by rw [← hc, hSP, card_places]
    obtain ⟨j₀, hj₀⟩ : ∃ j, j ∉ P := by
      by_contra hcon
      push Not at hcon
      have : P = univ := eq_univ_of_forall hcon
      rw [this, card_univ, Fintype.card_fin] at hPc
      omega
    let wt : F → Fin k → F := fun t j => w j + t * ∏ i ∈ P, (a j - a i)
    have hinj : Function.Injective fun t => supp e (wt t) := by
      intro t t' h
      have h2 := congrFun (supp_injective e h) j₀
      have h3 : ∏ i ∈ P, (a j₀ - a i) ≠ 0 := by
        rw [prod_ne_zero_iff]
        intro i hi h
        exact hj₀ (a.injective (sub_eq_zero.1 h) ▸ hi)
      exact mul_right_cancel₀ h3 (add_left_cancel h2)
    refine h4.trans ?_
    rw [← hF, ← card_univ, ← card_image_of_injective _ hinj]
    apply card_le_card
    intro T' hT'
    obtain ⟨t, _, rfl⟩ := mem_image.1 hT'
    refine mem_filter.2 ⟨mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _,
      p + Polynomial.C t * ∏ i ∈ P, (Polynomial.X - Polynomial.C (a i)), ?_, ?_⟩), ?_⟩
    · apply Polynomial.natDegree_add_le_of_degree_le hp
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, hPc]
    · intro j
      simp [wt, h1, Polynomial.eval_prod]
    · intro x hx
      rw [hSP] at hx
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      rw [mem_supp]
      have : ∏ i ∈ P, (a j - a i) = 0 := prod_eq_zero hj (sub_self _)
      simp [wt, this]

/-- Renaming the positions gives a system again. -/
theorem System.map {k D : ℕ} {𝒞 : Finset (Finset α)} (h : System k D 𝒞) (σ : Equiv.Perm α) :
    System k D (𝒞.map (mapEmbedding σ.toEmbedding).toEmbedding) := by
  have hm : ∀ T, T ∈ 𝒞.map (mapEmbedding σ.toEmbedding).toEmbedding ↔
      ∃ T₀ ∈ 𝒞, T₀.map σ.toEmbedding = T := by
    intro T; simp [mem_map]
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨T₀, h1, rfl⟩ := (hm T).1 hT
    rw [card_map, h.card _ h1]
  · intro T hT T' hT' hne
    obtain ⟨T₀, h1, rfl⟩ := (hm T).1 hT
    obtain ⟨T₁, h2, rfl⟩ := (hm T').1 hT'
    rw [← map_inter, card_map]
    exact h.inter _ h1 _ h2 fun h => hne (by rw [h])
  · intro T hT S hS hc
    obtain ⟨T₀, h1, rfl⟩ := (hm T).1 hT
    obtain ⟨S₀, h2, rfl⟩ := subset_map_iff.1 hS
    rw [card_map] at hc
    refine (h.many T₀ h1 S₀ h2 hc).trans ?_
    rw [← card_map (mapEmbedding σ.toEmbedding).toEmbedding]
    apply card_le_card
    intro T' hT'
    obtain ⟨T₁, h3, rfl⟩ := mem_map.1 hT'
    rw [mem_filter] at h3
    exact mem_filter.2 ⟨mem_map_of_mem _ h3.1, by simpa using h3.2⟩

/-- Lemma 9: if a sum over the system is never positive, whatever the names of the positions, then
the sum over all supports with `k` elements is not positive. -/
theorem sum_nonpos_of_system [Fintype α] {k : ℕ} {𝒞 : Finset (Finset α)} (hne : 𝒞.Nonempty)
    (hk : ∀ T ∈ 𝒞, #T = k) (f : Finset α → ℤ)
    (hf : ∀ σ : Equiv.Perm α, ∑ T ∈ 𝒞, f (T.map σ.toEmbedding) ≤ 0) :
    ∑ T ∈ univ.powersetCard k, f T ≤ 0 := by
  classical
  obtain ⟨T₀, hT₀⟩ := hne
  set c := ∑ σ : Equiv.Perm α, f (T₀.map σ.toEmbedding) with hc
  have hconst : ∀ T, #T = k → ∑ σ : Equiv.Perm α, f (T.map σ.toEmbedding) = c := by
    intro T hT
    obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm α, T₀.map τ.toEmbedding = T := by
      have e : {x // x ∈ T₀} ≃ {x // x ∈ T} :=
        Fintype.equivOfCardEq (by simp [hT, hk T₀ hT₀])
      refine ⟨e.extendSubtype, eq_of_subset_of_card_le ?_ (by rw [card_map, hT, hk T₀ hT₀])⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      exact e.extendSubtype_mem y hy
    rw [hc, ← Equiv.sum_comp (Equiv.mulRight τ) fun σ => f (T₀.map σ.toEmbedding)]
    apply sum_congr rfl
    intro σ _
    rw [← hτ, map_map]
    rfl
  have h1 : #𝒞 * c ≤ 0 := by
    have : ∑ σ : Equiv.Perm α, ∑ T ∈ 𝒞, f (T.map σ.toEmbedding) = #𝒞 * c := by
      rw [sum_comm, sum_congr rfl fun T hT => hconst T (hk T hT), sum_const, nsmul_eq_mul]
    rw [← this]
    exact sum_nonpos fun σ _ => hf σ
  have hpos : (0 : ℤ) < #𝒞 := by exact_mod_cast card_pos.2 ⟨T₀, hT₀⟩
  have hc0 : c ≤ 0 := by by_contra h; push Not at h; nlinarith [mul_pos hpos h]
  have h2 : (Fintype.card (Equiv.Perm α) : ℤ) * ∑ T ∈ univ.powersetCard k, f T
      = #((univ : Finset α).powersetCard k) * c := by
    have e1 : ∑ T ∈ univ.powersetCard k, ∑ σ : Equiv.Perm α, f (T.map σ.toEmbedding)
        = #((univ : Finset α).powersetCard k) * c := by
      rw [sum_congr rfl fun T hT => hconst T (mem_powersetCard.1 hT).2, sum_const, nsmul_eq_mul]
    rw [← e1, sum_comm, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro σ _
    symm
    apply sum_nbij' (fun T => T.map σ.toEmbedding) (fun T => T.map σ.symm.toEmbedding)
    · intro T hT; simpa [mem_powersetCard] using hT
    · intro T hT; simpa [mem_powersetCard] using hT
    · intro T _; ext x; simp
    · intro T _; ext x; simp
    · intro T _; rfl
  have h3 : (0 : ℤ) < Fintype.card (Equiv.Perm α) := by exact_mod_cast Fintype.card_pos
  by_contra hcon
  push Not at hcon
  have h4 : (#((univ : Finset α).powersetCard k) : ℤ) * c ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hc0
  nlinarith [mul_pos h3 hcon]

end SignedSets
