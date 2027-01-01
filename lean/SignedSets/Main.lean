import SignedSets.Vectors
import SignedSets.Push
import SignedSets.Code

/-!
# The upper and the lower bound
-/
open Finset Matrix
namespace SignedSets
variable {n k D : ℕ}

/-! ### The numbers `J`, `K` and `g` are really attained maxima -/

theorem bddAbove_of (P : Finset (Fin n → ℤ) → Prop)
    (h : ∀ F, P F → ∀ v ∈ F, IsSigned k v) : BddAbove {m | ∃ F, #F = m ∧ P F} := by
  refine ⟨#(allSigned n k), ?_⟩
  rintro m ⟨F, rfl, hF⟩
  exact card_le_card fun v hv => mem_allSigned (h F hF v hv)

theorem attained (P : Finset (Fin n → ℤ) → Prop) (h0 : P ∅)
    (h : ∀ F, P F → ∀ v ∈ F, IsSigned k v) : ∃ F, #F = sSup {m | ∃ F, #F = m ∧ P F} ∧ P F := by
  have hne : {m | ∃ F, #F = m ∧ P F}.Nonempty := ⟨0, ∅, rfl, h0⟩
  exact Nat.sSup_mem hne (bddAbove_of P h)

theorem le_J {F : Finset (Fin n → ℤ)} (h1 : ∀ v ∈ F, IsSigned k v)
    (h2 : ∀ v ∈ F, ∀ w ∈ F, v ≠ w → v ⬝ᵥ w ≠ -D) : #F ≤ J n k D :=
  le_csSup (bddAbove_of _ fun _ h => h.1) ⟨F, rfl, h1, h2⟩

theorem le_K {F : Finset (Fin n → ℤ)} (h1 : ∀ v ∈ F, IsSigned k v)
    (h2 : ∀ v ∈ F, ∀ w ∈ F, v ≠ w → ¬ v ⬝ᵥ w ≤ -D) : #F ≤ K n k D :=
  le_csSup (bddAbove_of _ fun _ h => h.1) ⟨F, rfl, h1, h2⟩

theorem J_spec (n k D : ℕ) : ∃ F : Finset (Fin n → ℤ), #F = J n k D ∧ (∀ v ∈ F, IsSigned k v) ∧
    ∀ v ∈ F, ∀ w ∈ F, v ≠ w → v ⬝ᵥ w ≠ -D :=
  attained (k := k) _ (by simp) fun _ h => h.1

theorem K_spec (n k D : ℕ) : ∃ F : Finset (Fin n → ℤ), #F = K n k D ∧ (∀ v ∈ F, IsSigned k v) ∧
    ∀ v ∈ F, ∀ w ∈ F, v ≠ w → ¬ v ⬝ᵥ w ≤ -D :=
  attained (k := k) _ (by simp) fun _ h => h.1

theorem K_le_J (n k D : ℕ) : K n k D ≤ J n k D := by
  obtain ⟨F, h1, h2, h3⟩ := K_spec n k D
  rw [← h1]
  exact le_J h2 fun v hv w hw hne h => h3 v hv w hw hne h.le

theorem signed_of_plus_minus {p q : ℕ} {v : Fin n → ℤ}
    (h : (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧ #{i | v i = 1} = p ∧ #{i | v i = -1} = q) :
    IsSigned (p + q) v := by
  refine ⟨h.1, ?_⟩
  have := card_plus h.1
  unfold neg pos at this
  rw [← this, h.2.1, h.2.2]

theorem le_g {p q : ℕ} {F : Finset (Fin n → ℤ)}
    (h1 : ∀ v ∈ F, (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧ #{i | v i = 1} = p ∧ #{i | v i = -1} = q)
    (h2 : ∀ v ∈ F, ∀ w ∈ F, v ≠ w → v ⬝ᵥ w ≠ -(2 * q)) : #F ≤ g n p q :=
  le_csSup (bddAbove_of (k := p + q) _ fun _ h v hv => signed_of_plus_minus (h.1 v hv))
    ⟨F, rfl, h1, h2⟩

theorem g_spec (n p q : ℕ) : ∃ F : Finset (Fin n → ℤ), #F = g n p q ∧
    (∀ v ∈ F, (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧ #{i | v i = 1} = p ∧ #{i | v i = -1} = q) ∧
    ∀ v ∈ F, ∀ w ∈ F, v ≠ w → v ⬝ᵥ w ≠ -(2 * q) :=
  attained (k := p + q) _ (by simp) fun _ h v hv => signed_of_plus_minus (h.1 v hv)

/-! ### The upper bound -/

/-- Property (1) for a family without the product `-D`. -/
theorem good_patterns (hD : 0 < D) {F : Finset (Fin n → ℤ)}
    (hF : ∀ v ∈ F, ∀ w ∈ F, v ≠ w → v ⬝ᵥ w ≠ -D) : Good k D (patterns F) := by
  intro T T' _ _ hc X hX Y hY hop
  have h1 := patterns_sub F T X hX
  have h2 := patterns_sub F T' Y hY
  have hd : diff T X T' Y = T ∩ T' := by
    unfold diff
    rw [filter_eq_self]
    intro i hi
    have := hop i hi
    tauto
  have hdot : vec T X ⬝ᵥ vec T' Y = -D := by
    rw [dot_vec h1 h2, hd, hc]; ring
  refine hF _ (mem_filter.1 hX).2 _ (mem_filter.1 hY).2 (fun h => ?_) hdot
  rw [h] at hdot
  have := dot_self_nonneg (vec T' Y)
  omega

/-- Lemmas 9 and 10 together. -/
theorem gain_le_miss_all (hD : 0 < D) (hDk : D < k) (hn : k * 2 ^ (2 * k + 1) ≤ n)
    {G : Finset (Fin n) → Finset (Finset (Fin n))} (hsub : ∀ T, ∀ X ∈ G T, X ⊆ T)
    (hG : Good k D G) (hdown : ∀ T, ∀ X ∈ G T, ∀ Y, Y ⊆ X → Y ∈ G T) :
    ∑ T ∈ univ.powersetCard k, #(gain D G T) ≤ ∑ T ∈ univ.powersetCard k, #(missAll D G T) := by
  obtain ⟨𝒞, hne, h𝒞⟩ := exists_system (α := Fin n) hDk (by simpa using hn)
  have h := sum_nonpos_of_system hne h𝒞.card
    (fun T => (#(gain D G T) : ℤ) - #(missAll D G T)) (fun σ => by
      have hσ := h𝒞.map σ
      have hp : Pushed D (𝒞.map (mapEmbedding σ.toEmbedding).toEmbedding) G := by
        refine ⟨hsub, hdown, ?_⟩
        intro T hT T' hT' hc X hX hXS hY
        refine hG T T' (hσ.card T hT) (hσ.card T' hT') hc X hX _ hY fun i hi => ?_
        simp [mem_sdiff, hi]
      have := gain_le_missAll hσ hp hD hDk
      rw [sum_map, sum_map] at this
      rw [sum_sub_distrib, sub_nonpos]
      exact_mod_cast this)
  rw [sum_sub_distrib, sub_nonpos] at h
  exact_mod_cast h

/-- The sets in `G T` with exactly `D / 2` elements. -/
def middle (D : ℕ) (G : Finset (Fin n) → Finset (Finset (Fin n))) (T : Finset (Fin n)) :
    Finset (Finset (Fin n)) := (G T).filter (2 * #· = D)

/-- The number of subsets of a `k`-element set with fewer than `D / 2` elements. -/
def low (k D : ℕ) : ℕ := ∑ j ∈ (range D).filter (2 * · < D), k.choose j

theorem card_low (T : Finset (Fin n)) (hT : #T = k) :
    #(T.powerset.filter (2 * #· < D)) = low k D := by
  unfold low
  rw [card_eq_sum_card_fiberwise (f := card) (t := (range D).filter (2 * · < D))]
  · apply sum_congr rfl
    intro j hj
    rw [mem_filter] at hj
    rw [← hT, ← card_powersetCard]
    congr 1
    ext X
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hj.2⟩, h2⟩
  · intro X hX
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq, mem_range] at hX ⊢
    exact ⟨by omega, hX.2⟩

/-- Lemma 8, first part. -/
theorem card_split {G : Finset (Fin n) → Finset (Finset (Fin n))} (hsub : ∀ T, ∀ X ∈ G T, X ⊆ T)
    (T : Finset (Fin n)) (hT : #T = k) :
    #(G T) + #(missAll D G T) = low k D + #(middle D G T) + #(gain D G T) := by
  have h1 : #(G T) = #((G T).filter (2 * #· < D)) + #(middle D G T) + #(gain D G T) := by
    rw [← card_filter_add_card_filter_not (s := G T) (2 * #· < D), add_assoc]
    congr 1
    rw [← card_filter_add_card_filter_not (s := (G T).filter _) (2 * #· = D), filter_filter,
      filter_filter]
    unfold middle gain
    congr 2 <;> apply filter_congr <;> intro X _ <;> omega
  have h2 : low k D = #((G T).filter (2 * #· < D)) + #(missAll D G T) := by
    rw [← card_low T hT, ← card_filter_add_card_filter_not (· ∈ G T), filter_filter, filter_filter]
    congr 2
    ext X
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hsub T X h.1, h.2, h.1⟩⟩
  omega

/-- After the pushes, `J n k D` is the number of sets in families `G T` with property (1). -/
theorem exists_pushed (hD : 0 < D) :
    ∃ G : Finset (Fin n) → Finset (Finset (Fin n)), (∀ T, ∀ X ∈ G T, X ⊆ T) ∧ Good k D G ∧
      (∀ T, ∀ X ∈ G T, ∀ Y, Y ⊆ X → Y ∈ G T) ∧
      J n k D = ∑ T ∈ univ.powersetCard k, #(G T) := by
  obtain ⟨F, h1, h2, h3⟩ := J_spec n k D
  obtain ⟨G, g1, g2, g3, g4⟩ := exists_down (patterns F) (patterns_sub F) (good_patterns (k := k) hD h3)
  refine ⟨G, g2, g3, g4, ?_⟩
  rw [← h1, ← famOf_patterns h2, card_famOf (patterns_sub F)]
  exact sum_congr rfl fun T _ => (g1 T).symm

theorem upper (hD : 0 < D) (hDk : D < k) (hn : k * 2 ^ (2 * k + 1) ≤ n) :
    ∃ G : Finset (Fin n) → Finset (Finset (Fin n)), (∀ T, ∀ X ∈ G T, X ⊆ T) ∧ Good k D G ∧
      J n k D ≤ low k D * n.choose k + ∑ T ∈ univ.powersetCard k, #(middle D G T) := by
  obtain ⟨G, g2, g3, g4, h5⟩ := exists_pushed (n := n) (k := k) hD
  refine ⟨G, g2, g3, ?_⟩
  have h4 := gain_le_miss_all hD hDk hn g2 g3 g4
  have h6 : ∑ T ∈ univ.powersetCard k, (#(G T) + #(missAll D G T)) =
      ∑ T ∈ univ.powersetCard k, (low k D + #(middle D G T) + #(gain D G T)) :=
    sum_congr rfl fun T hT => card_split g2 T (mem_powersetCard.1 hT).2
  simp only [sum_add_distrib, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    smul_eq_mul] at h6
  rw [h5, mul_comm (low k D)]
  omega

/-- Lemma 8, second part: the sets with exactly `d = D / 2` elements. -/
theorem middle_le_g {d : ℕ} {G : Finset (Fin n) → Finset (Finset (Fin n))}
    (hsub : ∀ T, ∀ X ∈ G T, X ⊆ T) (hG : Good k (2 * d) G) :
    ∑ T ∈ univ.powersetCard k, #(middle (2 * d) G T) ≤ g n (k - d) d := by
  have hsub' : ∀ T, ∀ X ∈ middle (2 * d) G T, X ⊆ T := fun T X h => hsub T X (mem_filter.1 h).1
  rw [← card_famOf hsub']
  apply le_g
  · intro v hv
    obtain ⟨T, X, hT, hX, rfl⟩ := mem_famOf.1 hv
    have h1 := card_plus (vec_entries T X)
    rw [pos_vec (hsub' T X hX), neg_vec] at h1
    have h2 := (mem_filter.1 hX).2
    refine ⟨vec_entries T X, by omega, ?_⟩
    have h3 := neg_vec T X
    unfold neg at h3
    rw [h3]; omega
  · intro v hv w hw _ hdot
    obtain ⟨T, X, hT, hX, rfl⟩ := mem_famOf.1 hv
    obtain ⟨T', Y, hT', hY, rfl⟩ := mem_famOf.1 hw
    rw [dot_vec (hsub' T X hX) (hsub' T' Y hY)] at hdot
    have h1 := card_le_card (diff_subset T X T' Y)
    have h2 := (card_le_card (diff_subset_union T X T' Y)).trans (card_union_le _ _)
    have h3 := (mem_filter.1 hX).2
    have h4 := (mem_filter.1 hY).2
    have h5 : #(T ∩ T') = 2 * d := by omega
    have h6 : diff T X T' Y = T ∩ T' :=
      eq_of_subset_of_card_le (diff_subset T X T' Y) (by omega)
    refine hG T T' hT hT' h5 X (mem_filter.1 hX).1 Y (mem_filter.1 hY).1 fun i hi => ?_
    rw [← h6] at hi
    have := (mem_filter.1 hi).2
    tauto

/-! ### The lower bound -/

/-- All sets with fewer than `D / 2` minuses. -/
def lowFam (n k D : ℕ) : Finset (Fin n → ℤ) := famOf k fun T => T.powerset.filter (2 * #· < D)

theorem card_lowFam : #(lowFam n k D) = low k D * n.choose k := by
  rw [lowFam, card_famOf fun T X h => mem_powerset.1 (mem_filter.1 h).1,
    sum_congr rfl fun T hT => card_low T (mem_powersetCard.1 hT).2]
  simp [mul_comm]

theorem mem_lowFam {v : Fin n → ℤ} (h : v ∈ lowFam n k D) : IsSigned k v ∧ 2 * #(neg v) < D := by
  obtain ⟨T, X, hT, hX, rfl⟩ := mem_famOf.1 h
  rw [mem_filter, mem_powerset] at hX
  exact ⟨isSigned_vec hX.1 hT, by rw [neg_vec]; exact hX.2⟩

theorem dot_ge' {v w : Fin n → ℤ} (hv : IsSigned k v) (hw : IsSigned k w) :
    -((#(neg v) + #(neg w) : ℕ) : ℤ) ≤ v ⬝ᵥ w := by
  have := dot_ge (neg_subset_pos v) (neg_subset_pos w)
  rwa [vec_pos_neg hv.1, vec_pos_neg hw.1] at this

theorem low_le_K : low k D * n.choose k ≤ K n k D := by
  rw [← card_lowFam]
  apply le_K (fun v hv => (mem_lowFam hv).1)
  intro v hv w hw _ h
  have h1 := mem_lowFam hv
  have h2 := mem_lowFam hw
  have := dot_ge' h1.1 h2.1
  omega

theorem low_add_g_le_K {d : ℕ} (hdk : d ≤ k) :
    low k (2 * d) * n.choose k + g n (k - d) d ≤ K n k (2 * d) := by
  obtain ⟨F, h1, h2, h3⟩ := g_spec n (k - d) d
  have h2' : ∀ v ∈ F, IsSigned k v ∧ #(neg v) = d := fun v hv => by
    have := signed_of_plus_minus (h2 v hv)
    rw [Nat.sub_add_cancel hdk] at this
    exact ⟨this, (h2 v hv).2.2⟩
  have hdisj : Disjoint (lowFam n k (2 * d)) F := by
    rw [disjoint_left]
    intro v hv hv'
    have := (mem_lowFam hv).2
    have := (h2' v hv').2
    omega
  rw [← card_lowFam, ← h1, ← card_union_of_disjoint hdisj]
  have hall : ∀ v ∈ lowFam n k (2 * d) ∪ F, IsSigned k v ∧ #(neg v) ≤ d ∧
      (v ∈ F ∨ #(neg v) < d) := by
    intro v hv
    rcases mem_union.1 hv with h | h
    · have := mem_lowFam h
      exact ⟨this.1, by omega, Or.inr (by omega)⟩
    · exact ⟨(h2' v h).1, (h2' v h).2.le, Or.inl h⟩
  apply le_K (fun v hv => (hall v hv).1)
  intro v hv w hw hne h
  obtain ⟨a1, a2, a3⟩ := hall v hv
  obtain ⟨b1, b2, b3⟩ := hall w hw
  have h4 := dot_ge' a1 b1
  push_cast at h h4
  rcases a3 with a3 | a3
  · rcases b3 with b3 | b3
    · exact h3 v a3 w b3 hne (by omega)
    · omega
  · omega

/-! ### `D = k` -/

theorem dot_ge_neg_k {v w : Fin n → ℤ} (hv : IsSigned k v) (hw : IsSigned k w) :
    -(k : ℤ) ≤ v ⬝ᵥ w := by
  have h := dot_vec (neg_subset_pos v) (neg_subset_pos w)
  rw [vec_pos_neg hv.1, vec_pos_neg hw.1] at h
  have h1 := card_le_card (diff_subset (pos v) (neg v) (pos w) (neg w))
  have h2 : #(pos v ∩ pos w) ≤ k := (card_le_card inter_subset_left).trans hv.2.le
  omega

theorem J_le_K_self (n k : ℕ) : J n k k ≤ K n k k := by
  obtain ⟨F, h1, h2, h3⟩ := J_spec n k k
  rw [← h1]
  exact le_K h2 fun v hv w hw hne h =>
    h3 v hv w hw hne (le_antisymm h (dot_ge_neg_k (h2 v hv) (h2 w hw)))

theorem J_self_le (hk : 0 < k) : J n k k ≤ 2 ^ (k - 1) * n.choose k := by
  obtain ⟨F, h1, h2, h3⟩ := J_spec n k k
  have hG := good_patterns (k := k) hk h3
  rw [← h1, ← famOf_patterns h2, card_famOf (patterns_sub F)]
  have : ∀ T ∈ (univ : Finset (Fin n)).powersetCard k, #(patterns F T) ≤ 2 ^ (k - 1) := by
    intro T hT
    have hT := (mem_powersetCard.1 hT).2
    have hd : Disjoint (patterns F T) ((patterns F T).image (T \ ·)) := by
      rw [disjoint_left]
      intro X hX hX'
      obtain ⟨Y, hY, rfl⟩ := mem_image.1 hX'
      refine hG T T hT hT (by rw [inter_self, hT]) _ hX Y hY fun i hi => ?_
      rw [inter_self] at hi
      simp [hi]
    have hi : #((patterns F T).image (T \ ·)) = #(patterns F T) := by
      apply card_image_of_injOn
      intro X hX Y hY h
      simp only at h
      rw [← Finset.sdiff_sdiff_eq_self (patterns_sub F T X hX),
        ← Finset.sdiff_sdiff_eq_self (patterns_sub F T Y hY), h]
    have hu : patterns F T ∪ (patterns F T).image (T \ ·) ⊆ T.powerset := by
      apply union_subset (filter_subset _ _)
      intro X hX
      obtain ⟨Y, _, rfl⟩ := mem_image.1 hX
      exact mem_powerset.2 sdiff_subset
    have := card_le_card hu
    rw [card_union_of_disjoint hd, hi, card_powerset, hT] at this
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ] at this
    simp only [Nat.add_sub_cancel]
    omega
  refine (sum_le_card_nsmul _ _ _ this).trans ?_
  simp [mul_comm]

theorem le_K_self (hk : 0 < k) : 2 ^ (k - 1) * n.choose k ≤ K n k k := by
  -- the smallest position of the support has a plus
  set G : Finset (Fin n) → Finset (Finset (Fin n)) := fun T =>
    T.powerset.filter fun X => ∀ i ∈ X, ∃ j ∈ T, j < i with hGdef
  have hsub : ∀ T, ∀ X ∈ G T, X ⊆ T := fun T X h => mem_powerset.1 (mem_filter.1 h).1
  have hcard : ∀ T ∈ (univ : Finset (Fin n)).powersetCard k, #(G T) = 2 ^ (k - 1) := by
    intro T hT
    have hT := (mem_powersetCard.1 hT).2
    have hne : T.Nonempty := by rw [← card_pos]; omega
    have : G T = (T.erase (T.min' hne)).powerset := by
      ext X
      simp only [hGdef, mem_filter, mem_powerset, subset_erase]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun h => ?_⟩
        obtain ⟨j, hj, hlt⟩ := h2 _ h
        exact absurd (T.min'_le j hj) (not_le.2 hlt)
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun i hi => ⟨_, T.min'_mem hne, ?_⟩⟩
        exact lt_of_le_of_ne (T.min'_le i (h1 hi)) fun h => h2 (h ▸ hi)
    rw [this, card_powerset, card_erase_of_mem (T.min'_mem hne), hT]
  have h1 : 2 ^ (k - 1) * n.choose k = #(famOf k G) := by
    rw [card_famOf hsub, sum_congr rfl hcard]
    simp [mul_comm]
  rw [h1]
  apply le_K
  · intro v hv
    obtain ⟨T, X, hT, hX, rfl⟩ := mem_famOf.1 hv
    exact isSigned_vec (hsub T X hX) hT
  · intro v hv w hw _ hle
    obtain ⟨T, X, hT, hX, rfl⟩ := mem_famOf.1 hv
    obtain ⟨T', Y, hT', hY, rfl⟩ := mem_famOf.1 hw
    rw [dot_vec (hsub T X hX) (hsub T' Y hY)] at hle
    have a1 := card_le_card (diff_subset T X T' Y)
    have a2 : #(T ∩ T') ≤ #T := card_le_card inter_subset_left
    have a3 : T ∩ T' = T := eq_of_subset_of_card_le inter_subset_left (by omega)
    have a4 : T = T' := eq_of_subset_of_card_le (inter_eq_left.1 a3) (by omega)
    subst a4
    have a5 : diff T X T Y = T ∩ T := eq_of_subset_of_card_le (diff_subset T X T Y) (by omega)
    have hne : T.Nonempty := by rw [← card_pos]; omega
    have a6 : T.min' hne ∈ diff T X T Y := by rw [a5, inter_self]; exact T.min'_mem hne
    have a7 := (mem_filter.1 a6).2
    have a8 : ∀ Z ∈ G T, T.min' hne ∉ Z := by
      intro Z hZ h
      obtain ⟨j, hj, hlt⟩ := (mem_filter.1 hZ).2 _ h
      exact absurd (T.min'_le j hj) (not_le.2 hlt)
    exact a7 (iff_of_false (a8 X hX) (a8 Y hY))

theorem low_even (k d : ℕ) : low k (2 * d) = ∑ j ∈ range d, k.choose j := by
  unfold low
  congr 1; ext j; simp only [mem_filter, mem_range]; omega

theorem low_odd (k d : ℕ) : low k (2 * d + 1) = ∑ j ∈ range (d + 1), k.choose j := by
  unfold low
  congr 1; ext j; simp only [mem_filter, mem_range]; omega

end SignedSets
