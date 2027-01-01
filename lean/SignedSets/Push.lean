import SignedSets.Imports

/-!
# Pushing up

`G T` is a family of subsets of `T`: the sets of minus positions that occur on the support `T`.
The push at `i` is Mathlib's down-compression of every `G T`.
-/
open Finset
namespace SignedSets
variable {α : Type*} [DecidableEq α]

/-- Property (1): if two supports have exactly `D` common positions, no pattern on the one is
opposite to a pattern on the other at all common positions. -/
def Good (k D : ℕ) (G : Finset α → Finset (Finset α)) : Prop :=
  ∀ T T' : Finset α, #T = k → #T' = k → #(T ∩ T') = D → ∀ X ∈ G T, ∀ Y ∈ G T',
    ¬ ∀ i ∈ T ∩ T', (i ∈ X ↔ i ∉ Y)

/-- Lemma 7: the push at `i` keeps property (1). -/
theorem Good.push {k D : ℕ} {G : Finset α → Finset (Finset α)}
    (hG : Good k D G) (i : α) :
    Good k D fun T => Down.compression i (G T) := by
  -- a pattern after the push comes from one that differs at most at `i`
  have aux : ∀ T X, X ∈ Down.compression i (G T) → ∃ X₀ ∈ G T, ∀ j, j ≠ i → (j ∈ X₀ ↔ j ∈ X) := by
    intro T X hX
    rcases Down.mem_compression.1 hX with h | h
    · exact ⟨X, h.1, fun _ _ => Iff.rfl⟩
    · exact ⟨_, h.2, fun j hj => by simp [hj]⟩
  -- a pattern with a minus at `i` did not change
  have aux2 : ∀ T X, X ∈ Down.compression i (G T) → i ∈ X → X ∈ G T ∧ X.erase i ∈ G T := by
    intro T X hX hi
    rcases Down.mem_compression.1 hX with h | h
    · exact h
    · rw [insert_eq_of_mem hi] at h; exact absurd h.2 h.1
  have aux3 : ∀ T T', #T = k → #T' = k → #(T ∩ T') = D → ∀ X ∈ Down.compression i (G T),
      ∀ Y ∈ Down.compression i (G T'), i ∈ X → i ∉ Y → ¬ ∀ j ∈ T ∩ T', (j ∈ X ↔ j ∉ Y) := by
    intro T T' hT hT' hD X hX Y hY hiX hiY hop
    obtain ⟨h1, h2⟩ := aux2 T X hX hiX
    rcases Down.mem_compression.1 hY with h | h
    · exact hG T T' hT hT' hD X h1 Y h.1 hop
    · refine hG T T' hT hT' hD _ h2 _ h.2 fun j hj => ?_
      by_cases hji : j = i
      · subst hji; simp
      · have := hop j hj
        simp [hji, this]
  intro T T' hT hT' hD X hX Y hY hop
  by_cases hi : i ∈ T ∩ T'
  · by_cases hiX : i ∈ X
    · exact aux3 T T' hT hT' hD X hX Y hY hiX ((hop i hi).1 hiX) hop
    · have hiY : i ∈ Y := by by_contra h; exact hiX ((hop i hi).2 h)
      refine aux3 T' T hT' hT (by rwa [inter_comm]) Y hY X hX hiY hiX fun j hj => ?_
      have := hop j (by rwa [inter_comm])
      tauto
  · obtain ⟨X₀, hX₀, h1⟩ := aux T X hX
    obtain ⟨Y₀, hY₀, h2⟩ := aux T' Y hY
    refine hG T T' hT hT' hD X₀ hX₀ Y₀ hY₀ fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [h1 j hji, h2 j hji]
    exact hop j hj

/-- The total number of minuses does not grow under a push, and it falls if something changes. -/
theorem sum_card_compression (i : α) (𝒜 : Finset (Finset α)) :
    ∑ X ∈ Down.compression i 𝒜, #X ≤ ∑ X ∈ 𝒜, #X ∧
    ((∃ X ∈ 𝒜, i ∈ X ∧ X.erase i ∉ 𝒜) →
      ∑ X ∈ Down.compression i 𝒜, #X < ∑ X ∈ 𝒜, #X) := by
  set φ : Finset α → Finset α := fun X => if X.erase i ∈ 𝒜 then X else X.erase i with hφ
  have himg : Down.compression i 𝒜 = 𝒜.image φ := by
    ext Y
    rw [Down.mem_compression, mem_image]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Y, h1, by simp [hφ, h2]⟩
      · have hi : i ∉ Y := fun h => h1 (by rwa [insert_eq_of_mem h] at h2)
        exact ⟨_, h2, by simp [hφ, erase_insert hi, h1]⟩
    · rintro ⟨X, hX, rfl⟩
      by_cases h : X.erase i ∈ 𝒜
      · left; simp only [hφ, h, ite_true]; exact ⟨hX, trivial⟩
      · right
        simp only [hφ, h, ite_false]
        have hi : i ∈ X := by by_contra hi; rw [erase_eq_of_notMem hi] at h; exact h hX
        rw [insert_erase hi]; exact ⟨not_false, hX⟩
  have hinj : Set.InjOn φ 𝒜 := by
    intro X hX Y hY hXY
    have hX' : X ∈ 𝒜 := hX
    have hY' : Y ∈ 𝒜 := hY
    by_cases h1 : X.erase i ∈ 𝒜 <;> by_cases h2 : Y.erase i ∈ 𝒜 <;>
      simp only [hφ, h1, h2, ite_true, ite_false] at hXY
    · exact hXY
    · rw [← hXY] at h2; exact absurd hX' h2
    · rw [hXY] at h1; exact absurd hY' h1
    · have hi : i ∈ X := by by_contra hi; rw [erase_eq_of_notMem hi] at h1; exact h1 hX'
      have hi' : i ∈ Y := by by_contra hi; rw [erase_eq_of_notMem hi] at h2; exact h2 hY'
      rw [← insert_erase hi, ← insert_erase hi', hXY]
  have hle : ∀ X ∈ 𝒜, #(φ X) ≤ #X := by
    intro X _
    by_cases h : X.erase i ∈ 𝒜 <;> simp only [hφ, h, ite_true, ite_false]
    · exact le_rfl
    · exact card_le_card (erase_subset _ _)
  rw [himg, sum_image hinj]
  refine ⟨sum_le_sum hle, ?_⟩
  rintro ⟨X, hX, hi, h⟩
  refine sum_lt_sum hle ⟨X, hX, ?_⟩
  simp only [hφ, h, ite_false]
  exact card_lt_card (erase_ssubset hi)

/-- Pushing until nothing changes gives families of the same sizes that contain all subsets of
their members. -/
theorem exists_down [Fintype α] {k D : ℕ} (G : Finset α → Finset (Finset α))
    (hsub : ∀ T, ∀ X ∈ G T, X ⊆ T) (hG : Good k D G) :
    ∃ G' : Finset α → Finset (Finset α), (∀ T, #(G' T) = #(G T)) ∧ (∀ T, ∀ X ∈ G' T, X ⊆ T) ∧
      Good k D G' ∧ ∀ T, ∀ X ∈ G' T, ∀ Y, Y ⊆ X → Y ∈ G' T := by
  induction hm : ∑ T, ∑ X ∈ G T, #X using Nat.strong_induction_on generalizing G with
  | _ m ih =>
    by_cases h : ∃ T, ∃ X ∈ G T, ∃ i ∈ X, X.erase i ∉ G T
    · obtain ⟨T, X, hX, i, hi, hne⟩ := h
      have hlt : ∑ T, ∑ X ∈ Down.compression i (G T), #X < m := by
        rw [← hm]
        exact sum_lt_sum (fun T _ => (sum_card_compression i (G T)).1)
          ⟨T, mem_univ _, (sum_card_compression i (G T)).2 ⟨X, hX, hi, hne⟩⟩
      obtain ⟨G', h1, h2, h3, h4⟩ := ih _ hlt (fun T => Down.compression i (G T)) (by
          intro T X hX
          rcases Down.mem_compression.1 hX with h | h
          · exact hsub T X h.1
          · exact (subset_insert _ _).trans (hsub T _ h.2)) (hG.push i) rfl
      exact ⟨G', fun T => (h1 T).trans (Down.card_compression i (G T)), h2, h3, h4⟩
    · push Not at h
      refine ⟨G, fun _ => rfl, hsub, hG, ?_⟩
      intro T X hX Y hYX
      induction hc : #(X \ Y) generalizing X with
      | zero =>
        have : X ⊆ Y := by rwa [card_eq_zero, sdiff_eq_empty_iff_subset] at hc
        rwa [subset_antisymm hYX this]
      | succ c ihc =>
        obtain ⟨i, hi⟩ : (X \ Y).Nonempty := by rw [← card_pos]; omega
        rw [mem_sdiff] at hi
        refine ihc (X.erase i) (h T X hX i hi.1) (subset_erase.2 ⟨hYX, hi.2⟩) ?_
        rw [erase_sdiff_comm, card_erase_of_mem (mem_sdiff.2 hi), hc]; omega

end SignedSets
