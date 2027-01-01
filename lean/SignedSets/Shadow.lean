import SignedSets.Imports

/-!
# The case of Katona's theorem that the proof needs

`𝒜` is a family of sets with `r` elements, and `|A \ B| ≤ s` for any two members.

* `card_le_card_shade`: the members have together at least `|𝒜|` different subsets with `s` elements.
* `card_mul_le_card_shade`: they have together at least `r / (s + 1) * |𝒜|` different subsets
  with `s + 1` elements.
-/
open Finset
namespace SignedSets
variable {α : Type*} [DecidableEq α]

/-- All sets with `s` elements that are contained in a member of `𝒜`. -/
def shade (s : ℕ) (𝒜 : Finset (Finset α)) : Finset (Finset α) := 𝒜.biUnion (powersetCard s)

theorem mem_shade {s : ℕ} {𝒜 : Finset (Finset α)} {Y : Finset α} :
    Y ∈ shade s 𝒜 ↔ ∃ A ∈ 𝒜, Y ⊆ A ∧ #Y = s := by
  simp [shade, mem_powersetCard]

/-- The function on `𝒜` that is 1 on the members that contain `I`. -/
def ind (𝒜 : Finset (Finset α)) (I : Finset α) : 𝒜 → ℚ := fun A => if I ⊆ A.1 then 1 else 0

theorem card_between {I A : Finset α} {s : ℕ} (hI : I ⊆ A) (hs : #I ≤ s) :
    #((A.powersetCard s).filter (I ⊆ ·)) = (#A - #I).choose (s - #I) := by
  rw [← card_sdiff_of_subset hI, ← card_powersetCard]
  apply card_nbij' (· \ I) (· ∪ I)
  · intro S hS
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hS
    simp only [mem_coe, mem_powersetCard]
    exact ⟨sdiff_subset_sdiff hS.1.1 subset_rfl, by rw [card_sdiff_of_subset hS.2, hS.1.2]⟩
  · intro S hS
    simp only [mem_coe, mem_powersetCard] at hS
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
    have hd : Disjoint S I := disjoint_of_subset_left hS.1 sdiff_disjoint
    refine ⟨⟨union_subset (hS.1.trans sdiff_subset) hI, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hd, hS.2]; omega
  · intro S hS
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hS
    exact sdiff_union_of_subset hS.2
  · intro S hS
    simp only [mem_coe, mem_powersetCard] at hS
    have hd : Disjoint S I := disjoint_of_subset_left hS.1 sdiff_disjoint
    exact union_sdiff_cancel_right hd

section
variable {𝒜 : Finset (Finset α)} {r s : ℕ}

/-- The span of the indicator functions of the sets in the shade. -/
def spanShade (s : ℕ) (𝒜 : Finset (Finset α)) : Submodule ℚ (𝒜 → ℚ) :=
  Submodule.span ℚ (Set.range fun S : shade s 𝒜 => ind 𝒜 S.1)

theorem ind_mem_span (hs : s ≤ r) (h𝒜 : ∀ A ∈ 𝒜, #A = r) {I : Finset α} (hI : #I ≤ s) :
    ind 𝒜 I ∈ spanShade s 𝒜 := by
  have hc : (((r - #I).choose (s - #I) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have key : ind 𝒜 I = (((r - #I).choose (s - #I) : ℕ) : ℚ)⁻¹ •
      ∑ S ∈ (shade s 𝒜).filter (I ⊆ ·), ind 𝒜 S := by
    funext A
    have hA := h𝒜 A.1 A.2
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    by_cases hIA : I ⊆ A.1
    · have : ∑ S ∈ (shade s 𝒜).filter (I ⊆ ·), ind 𝒜 S A
          = (((r - #I).choose (s - #I) : ℕ) : ℚ) := by
        rw [← hA, ← card_between hIA hI]
        unfold ind
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext S
        simp only [mem_filter, mem_shade, mem_powersetCard]
        constructor
        · rintro ⟨⟨⟨B, _, _, h⟩, h2⟩, h3⟩; exact ⟨⟨h3, h⟩, h2⟩
        · rintro ⟨⟨h3, h⟩, h2⟩; exact ⟨⟨⟨A.1, A.2, h3, h⟩, h2⟩, h3⟩
      rw [this, inv_mul_cancel₀ hc]
      simp [ind, hIA]
    · have : ∑ S ∈ (shade s 𝒜).filter (I ⊆ ·), ind 𝒜 S A = 0 := by
        apply sum_eq_zero
        intro S hS
        have : ¬ S ⊆ A.1 := fun h => hIA ((mem_filter.1 hS).2.trans h)
        simp [ind, this]
      rw [this]; simp [ind, hIA]
  rw [key]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro S hS
  exact Submodule.subset_span ⟨⟨S, (mem_filter.1 hS).1⟩, rfl⟩

theorem card_sdiff_eq_sum (A : 𝒜) (B : Finset α) :
    ((#(A.1 \ B) : ℕ) : ℚ) = #A.1 - ∑ x ∈ B, ind 𝒜 {x} A := by
  have h1 : ∑ x ∈ B, ind 𝒜 {x} A = #(A.1 ∩ B) := by
    unfold ind
    simp only [singleton_subset_iff]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, inter_comm, filter_mem_eq_inter]
  have h2 := card_sdiff_add_card_inter A.1 B
  rw [h1, ← h2]; push_cast; ring

theorem prod_mem_span (hs : s ≤ r) (h𝒜 : ∀ A ∈ 𝒜, #A = r) (B : Finset α) (m : ℕ) :
    ∀ I : Finset α, m + #I ≤ s →
      (fun A : 𝒜 => ind 𝒜 I A * ∏ j ∈ range m, ((#(A.1 \ B) : ℚ) - (j + 1))) ∈ spanShade s 𝒜 := by
  induction m with
  | zero =>
    intro I hI
    simpa using ind_mem_span hs h𝒜 (I := I) (by omega)
  | succ m ih =>
    intro I hI
    have key : (fun A : 𝒜 => ind 𝒜 I A * ∏ j ∈ range (m + 1), ((#(A.1 \ B) : ℚ) - (j + 1)))
        = ((r : ℚ) - (m + 1)) •
            (fun A : 𝒜 => ind 𝒜 I A * ∏ j ∈ range m, ((#(A.1 \ B) : ℚ) - (j + 1)))
          - ∑ x ∈ B, (fun A : 𝒜 => ind 𝒜 (insert x I) A *
              ∏ j ∈ range m, ((#(A.1 \ B) : ℚ) - (j + 1))) := by
      funext A
      have hins : ∀ x, ind 𝒜 (insert x I) A = ind 𝒜 {x} A * ind 𝒜 I A := by
        intro x
        unfold ind
        by_cases h1 : x ∈ A.1 <;> by_cases h2 : I ⊆ A.1 <;> simp [insert_subset_iff, h1, h2]
      rw [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, prod_range_succ]
      simp only [hins]
      rw [← sum_mul, ← sum_mul]
      have h3 := card_sdiff_eq_sum A B
      rw [h𝒜 A.1 A.2] at h3
      have h4 : ∑ x ∈ B, ind 𝒜 {x} A = r - (#(A.1 \ B) : ℚ) := by rw [h3]; ring
      rw [h4]; ring
    rw [key]
    apply Submodule.sub_mem
    · exact Submodule.smul_mem _ _ (ih I (by omega))
    · apply Submodule.sum_mem
      intro x _
      exact ih _ (by have := card_insert_le x I; omega)

/-- At least as many subsets with `s` elements as members. -/
theorem card_le_card_shade (hs : s ≤ r) (h𝒜 : ∀ A ∈ 𝒜, #A = r)
    (hd : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, #(A \ B) ≤ s) : #𝒜 ≤ #(shade s 𝒜) := by
  have hsingle : ∀ B : 𝒜, (Pi.single B 1 : 𝒜 → ℚ) ∈ spanShade s 𝒜 := by
    intro B
    have h := prod_mem_span hs h𝒜 B.1 s ∅ (by simp)
    have hc : (∏ j ∈ range s, ((0 : ℚ) - (j + 1))) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro j _
      have : (0 : ℚ) < j + 1 := by positivity
      linarith
    have key : (Pi.single B 1 : 𝒜 → ℚ) = (∏ j ∈ range s, ((0 : ℚ) - (j + 1)))⁻¹ •
        (fun A : 𝒜 => ind 𝒜 ∅ A * ∏ j ∈ range s, ((#(A.1 \ B.1) : ℚ) - (j + 1))) := by
      funext A
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hAB : A = B
      · subst hAB
        simp only [Pi.single_eq_same, ind, empty_subset, ite_true, sdiff_self, one_mul]
        simp only [bot_eq_empty, card_empty, Nat.cast_zero]
        rw [inv_mul_cancel₀ hc]
      · rw [Pi.single_eq_of_ne hAB]
        have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
        have hpos : 0 < #(A.1 \ B.1) := by
          rw [card_pos, sdiff_nonempty]
          intro hsub
          exact hne (eq_of_subset_of_card_le hsub (by rw [h𝒜 _ A.2, h𝒜 _ B.2]))
        have hle := hd _ A.2 _ B.2
        have : ∏ j ∈ range s, ((#(A.1 \ B.1) : ℚ) - (j + 1)) = 0 := by
          apply prod_eq_zero (i := #(A.1 \ B.1) - 1) (mem_range.2 (by omega))
          have : ((#(A.1 \ B.1) - 1 : ℕ) : ℚ) = (#(A.1 \ B.1) : ℚ) - 1 := by
            rw [Nat.cast_sub hpos]; simp
          rw [this]; ring
        rw [this]; simp
    rw [key]
    exact Submodule.smul_mem _ _ h
  have htop : spanShade s 𝒜 = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have : f = ∑ B : 𝒜, f B • (Pi.single B 1 : 𝒜 → ℚ) := by
      funext A
      simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun B _ => Submodule.smul_mem _ _ (hsingle B)
  have h1 : Module.finrank ℚ (spanShade s 𝒜) ≤ Fintype.card (shade s 𝒜) :=
    finrank_range_le_card _
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  simpa using h1

/-- The members have together at least `r / (s + 1) * |𝒜|` subsets with `s + 1` elements. -/
theorem card_mul_le_card_shade (hs : s < r) (h𝒜 : ∀ A ∈ 𝒜, #A = r)
    (hd : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, #(A \ B) ≤ s) : r * #𝒜 ≤ (s + 1) * #(shade (s + 1) 𝒜) := by
  classical
  set U := 𝒜.biUnion id with hU
  set link : α → Finset (Finset α) := fun x => (𝒜.filter (x ∈ ·)).image (·.erase x) with hlink
  have h1 : r * #𝒜 = ∑ x ∈ U, #(𝒜.filter (x ∈ ·)) := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := 𝒜)
      (fun x A => x ∈ A)
    unfold bipartiteAbove bipartiteBelow at this
    rw [this, mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro A hA
    rw [← h𝒜 A hA]
    congr 1
    ext x
    simp only [mem_filter, hU, mem_biUnion, id]
    exact ⟨fun h => ⟨⟨A, hA, h⟩, h⟩, fun h => h.2⟩
  have h2 : ∀ x ∈ U, #(𝒜.filter (x ∈ ·)) ≤ #((shade (s + 1) 𝒜).filter (x ∈ ·)) := by
    intro x _
    have e1 : #(link x) = #(𝒜.filter (x ∈ ·)) := by
      apply card_image_of_injOn
      intro A hA B hB hAB
      simp only [coe_filter, Set.mem_ofPred_eq] at hA hB
      have : insert x (A.erase x) = insert x (B.erase x) := by simp only at hAB; rw [hAB]
      rwa [insert_erase hA.2, insert_erase hB.2] at this
    have e2 : #(link x) ≤ #(shade s (link x)) := by
      apply card_le_card_shade (r := r - 1) (by omega)
      · intro A hA
        obtain ⟨A', hA', rfl⟩ := mem_image.1 hA
        rw [mem_filter] at hA'
        rw [card_erase_of_mem hA'.2, h𝒜 _ hA'.1]
      · intro A hA B hB
        obtain ⟨A', hA', rfl⟩ := mem_image.1 hA
        obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
        rw [mem_filter] at hA' hB'
        refine (card_le_card ?_).trans (hd _ hA'.1 _ hB'.1)
        intro y hy
        simp only [mem_sdiff, mem_erase] at hy ⊢
        exact ⟨hy.1.2, fun h => hy.2 ⟨hy.1.1, h⟩⟩
    have e3 : ∀ Y ∈ shade s (link x), x ∉ Y ∧ insert x Y ∈ shade (s + 1) 𝒜 := by
      intro Y hY
      obtain ⟨A, hA, hYA, hc⟩ := mem_shade.1 hY
      obtain ⟨A', hA', rfl⟩ := mem_image.1 hA
      rw [mem_filter] at hA'
      have hx : x ∉ Y := fun h => by simpa using hYA h
      refine ⟨hx, mem_shade.2 ⟨A', hA'.1, ?_, by rw [card_insert_of_notMem hx, hc]⟩⟩
      exact insert_subset hA'.2 (hYA.trans (erase_subset _ _))
    rw [← e1]
    refine e2.trans (card_le_card_of_injOn (insert x) ?_ ?_)
    · intro Y hY
      simp only [coe_filter, Set.mem_ofPred_eq]
      exact ⟨(e3 Y hY).2, mem_insert_self _ _⟩
    · intro Y hY Z hZ hYZ
      rw [← erase_insert (e3 Y hY).1, ← erase_insert (e3 Z hZ).1, hYZ]
  have h3 : ∑ x ∈ U, #((shade (s + 1) 𝒜).filter (x ∈ ·)) ≤ (s + 1) * #(shade (s + 1) 𝒜) := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := shade (s + 1) 𝒜)
      (fun x A => x ∈ A)
    unfold bipartiteAbove bipartiteBelow at this
    rw [this, mul_comm, ← smul_eq_mul]
    apply sum_le_card_nsmul
    intro Z hZ
    obtain ⟨_, _, _, hc⟩ := mem_shade.1 hZ
    rw [← hc]
    apply card_le_card
    intro x hx
    exact (mem_filter.1 hx).2
  rw [h1]
  exact (sum_le_sum h2).trans h3

end
end SignedSets
