import SignedSets.Shadow

/-!
# Vectors with exactly one minus, and shifting

A vector with one minus at `i` and pluses at `P` is the pair `(i, P)`. The positions are numbers.
-/
open Finset
namespace SignedSets

/-- Two such vectors have the scalar product `-2`. -/
def Conf (v w : ℕ × Finset ℕ) : Prop := v.1 ∈ w.2 ∧ w.1 ∈ v.2 ∧ Disjoint v.2 w.2

theorem Conf.symm {v w : ℕ × Finset ℕ} (h : Conf v w) : Conf w v := ⟨h.2.1, h.1, h.2.2.symm⟩

/-- `(i, P)` is a vector with `n` positions, one minus and `p` pluses. -/
def IsVec (n p : ℕ) (v : ℕ × Finset ℕ) : Prop := v.1 < n ∧ v.2 ⊆ range n ∧ v.1 ∉ v.2 ∧ #v.2 = p

/-- A family of such vectors without the scalar product `-2`. -/
structure Fam (n p : ℕ) (ℱ : Finset (ℕ × Finset ℕ)) : Prop where
  vec : ∀ v ∈ ℱ, IsVec n p v
  free : ∀ v ∈ ℱ, ∀ w ∈ ℱ, ¬ Conf v w

/-- Exchange the positions `i` and `j`. -/
def exch (i j : ℕ) (v : ℕ × Finset ℕ) : ℕ × Finset ℕ :=
  (Equiv.swap i j v.1, v.2.map (Equiv.swap i j).toEmbedding)

/-- The entry at `i` is smaller than the entry at `j`. -/
def Low (i j : ℕ) (v : ℕ × Finset ℕ) : Prop := v.1 = i ∨ (i ∉ v.2 ∧ j ∈ v.2)

instance (i j : ℕ) (v : ℕ × Finset ℕ) : Decidable (Low i j v) := by unfold Low; infer_instance

theorem exch_exch (i j : ℕ) (v : ℕ × Finset ℕ) : exch i j (exch i j v) = v := by
  unfold exch
  ext x <;> simp

theorem mem_exch {i j x : ℕ} {v : ℕ × Finset ℕ} : x ∈ (exch i j v).2 ↔ Equiv.swap i j x ∈ v.2 := by
  simp [exch, mem_map_equiv]

theorem Conf.exch {i j : ℕ} {v w : ℕ × Finset ℕ} (h : Conf v w) :
    Conf (exch i j v) (exch i j w) := by
  refine ⟨mem_exch.2 (by simpa [SignedSets.exch] using h.1),
    mem_exch.2 (by simpa [SignedSets.exch] using h.2.1), ?_⟩
  exact (disjoint_map _).2 h.2.2

/-- If only one of the two vectors is exchanged, a product `-2` was there before. -/
theorem conf_of_exch {i j : ℕ} (hij : i ≠ j) {v w : ℕ × Finset ℕ} (hv : v.1 ∉ v.2) (hw : w.1 ∉ w.2)
    (hl : Low i j v) (hl' : ¬ Low i j w) (h : Conf (SignedSets.exch i j v) w) : Conf v w := by
  obtain ⟨m, P⟩ := v
  obtain ⟨m', Q⟩ := w
  obtain ⟨h1, h2, h3⟩ := h
  rw [mem_exch] at h2
  have h3' : ∀ x, Equiv.swap i j x ∈ P → x ∉ Q := fun x hx => disjoint_left.1 h3 (mem_exch.2 hx)
  simp only [Low, not_or, not_and, SignedSets.exch] at hl hl' h1 h2 hv hw
  have hi := h3' i
  have hj := h3' j
  rw [Equiv.swap_apply_left] at hi
  rw [Equiv.swap_apply_right] at hj
  have ho : ∀ x, x ≠ i → x ≠ j → x ∈ P → x ∉ Q := fun x a b hx =>
    h3' x (by rwa [Equiv.swap_apply_of_ne_of_ne a b])
  refine ⟨?_, ?_, ?_⟩
  · rcases hl with rfl | ⟨a, b⟩
    · rw [Equiv.swap_apply_left] at h1
      by_contra hc; exact hl'.2 hc h1
    · have hmj : m ≠ j := by rintro rfl; exact hv b
      by_cases hmi : m = i
      · subst hmi
        rw [Equiv.swap_apply_left] at h1
        by_contra hc; exact hl'.2 hc h1
      · rwa [Equiv.swap_apply_of_ne_of_ne hmi hmj] at h1
  · by_cases hmj : m' = j
    · subst hmj
      rw [Equiv.swap_apply_right] at h2
      rcases hl with rfl | ⟨a, b⟩
      · exact absurd h2 hv
      · exact absurd h2 a
    · rwa [Equiv.swap_apply_of_ne_of_ne hl'.1 hmj] at h2
  · rw [disjoint_left]
    intro x hx hxQ
    simp only at hx hxQ
    by_cases hxi : x = i
    · subst hxi
      rcases hl with rfl | ⟨a, b⟩
      · exact hv hx
      · exact a hx
    · by_cases hxj : x = j
      · subst hxj
        have : i ∉ Q := hi hx
        exact hl'.2 this hxQ
      · exact ho x hxi hxj hx hxQ

/-- The shift of a family. -/
def shift (i j : ℕ) (ℱ : Finset (ℕ × Finset ℕ)) : Finset (ℕ × Finset ℕ) :=
  ℱ.image fun v => if Low i j v ∧ exch i j v ∉ ℱ then exch i j v else v

theorem shift_injOn (i j : ℕ) (ℱ : Finset (ℕ × Finset ℕ)) :
    Set.InjOn (fun v => if Low i j v ∧ exch i j v ∉ ℱ then exch i j v else v) (ℱ : Set _) := by
  intro v hv w hw h
  have hv' : v ∈ ℱ := hv
  have hw' : w ∈ ℱ := hw
  simp only at h
  split_ifs at h with h1 h2 h2
  · rw [← exch_exch i j v, h, exch_exch]
  · rw [h] at h1; exact absurd hw' h1.2
  · rw [← h] at h2; exact absurd hv' h2.2
  · exact h

theorem IsVec.exch {n p i j : ℕ} (hi : i < n) (hj : j < n) {v : ℕ × Finset ℕ} (h : IsVec n p v) :
    IsVec n p (exch i j v) := by
  have hs : ∀ x < n, Equiv.swap i j x < n := by
    intro x hx
    rw [Equiv.swap_apply_def]; split_ifs <;> assumption
  refine ⟨hs _ h.1, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_exch] at hx
    have := hs _ (mem_range.1 (h.2.1 hx))
    rw [Equiv.swap_apply_self] at this
    exact mem_range.2 this
  · rw [mem_exch]; simpa [SignedSets.exch] using h.2.2.1
  · simp [SignedSets.exch, h.2.2.2]

theorem Fam.shift {n p i j : ℕ} (hij : i < j) (hj : j < n) {ℱ : Finset (ℕ × Finset ℕ)}
    (h : Fam n p ℱ) : Fam n p (shift i j ℱ) := by
  constructor
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    split_ifs
    · exact (h.vec w hw).exch (hij.trans hj) hj
    · exact h.vec w hw
  · have key : ∀ v ∈ ℱ, ∀ w ∈ ℱ, Low i j v → ¬ (Low i j w ∧ SignedSets.exch i j w ∉ ℱ) →
        ¬ Conf (SignedSets.exch i j v) w := by
      intro v hv w hw hl hn hc
      by_cases hlw : Low i j w
      · have hin : SignedSets.exch i j w ∈ ℱ := by by_contra hcon; exact hn ⟨hlw, hcon⟩
        have := hc.exch (i := i) (j := j)
        rw [exch_exch] at this
        exact h.free v hv _ hin this
      · exact h.free v hv w hw (conf_of_exch hij.ne (h.vec v hv).2.2.1 (h.vec w hw).2.2.1 hl hlw hc)
    intro v hv w hw hc
    obtain ⟨v, hv₀, rfl⟩ := mem_image.1 hv
    obtain ⟨w, hw₀, rfl⟩ := mem_image.1 hw
    split_ifs at hc with h1 h2 h2
    · have := hc.exch (i := i) (j := j)
      rw [exch_exch, exch_exch] at this
      exact h.free v hv₀ w hw₀ this
    · exact key v hv₀ w hw₀ h1.1 h2 hc
    · exact key w hw₀ v hv₀ h2.1 h1 hc.symm
    · exact h.free v hv₀ w hw₀ hc

/-- A number that falls with every exchange. -/
def height (n : ℕ) (v : ℕ × Finset ℕ) : ℕ := ∑ x ∈ v.2, x + (n - v.1)

theorem height_exch {n p i j : ℕ} (hij : i < j) (hj : j < n) {v : ℕ × Finset ℕ}
    (h : IsVec n p v) (hl : Low i j v) : height n (exch i j v) < height n v := by
  obtain ⟨m, P⟩ := v
  obtain ⟨h1, h2, h3, _⟩ := h
  simp only at h1 h2 h3
  simp only [height, exch, sum_map, Equiv.coe_toEmbedding]
  have hsum : ∑ x ∈ P, Equiv.swap i j x ≤ ∑ x ∈ P, x + (if i ∈ P then j - i else 0) ∧
      (i ∉ P → j ∈ P → ∑ x ∈ P, Equiv.swap i j x < ∑ x ∈ P, x) ∧
      (i ∉ P → ∑ x ∈ P, Equiv.swap i j x ≤ ∑ x ∈ P, x) := by
    have e3 : i ∉ P → ∀ x ∈ P, Equiv.swap i j x ≤ x := by
      intro hi x hx
      have hxi : x ≠ i := fun h => hi (h ▸ hx)
      by_cases hxj : x = j
      · subst hxj; rw [Equiv.swap_apply_right]; exact hij.le
      · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    refine ⟨?_, ?_, fun hi => sum_le_sum (e3 hi)⟩
    · by_cases hi : i ∈ P
      · rw [ite_eq_left hi, ← add_sum_erase P _ hi, ← add_sum_erase P (fun x => x) hi,
          Equiv.swap_apply_left]
        have : ∑ x ∈ P.erase i, Equiv.swap i j x ≤ ∑ x ∈ P.erase i, x := by
          apply sum_le_sum
          intro x hx
          have hxi := (mem_erase.1 hx).1
          by_cases hxj : x = j
          · subst hxj; rw [Equiv.swap_apply_right]; exact hij.le
          · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
        omega
      · rw [ite_eq_right hi]; exact sum_le_sum (e3 hi)
    · intro hi hjP
      exact sum_lt_sum (e3 hi) ⟨j, hjP, by rw [Equiv.swap_apply_right]; exact hij⟩
  simp only [Low] at hl
  by_cases hm : m = i
  · subst hm
    rw [Equiv.swap_apply_left]
    have := hsum.2.2 h3
    omega
  · obtain ⟨a, b⟩ := hl.resolve_left hm
    have hmj : m ≠ j := fun h => h3 (h ▸ b)
    rw [Equiv.swap_apply_of_ne_of_ne hm hmj]
    have := hsum.2.1 a b
    omega

/-- Every family can be replaced by a shifted one of the same size. -/
theorem exists_shifted {n p : ℕ} (ℱ : Finset (ℕ × Finset ℕ)) (h : Fam n p ℱ) :
    ∃ 𝒢, #𝒢 = #ℱ ∧ Fam n p 𝒢 ∧ ∀ i j, i < j → j < n → ∀ v ∈ 𝒢, Low i j v → exch i j v ∈ 𝒢 := by
  induction hm : ∑ v ∈ ℱ, height n v using Nat.strong_induction_on generalizing ℱ with
  | _ m ih =>
    by_cases hs : ∀ i j, i < j → j < n → ∀ v ∈ ℱ, Low i j v → exch i j v ∈ ℱ
    · exact ⟨ℱ, rfl, h, hs⟩
    · push Not at hs
      obtain ⟨i, j, hij, hj, v, hv, hl, hn⟩ := hs
      have hlt : ∑ v ∈ shift i j ℱ, height n v < m := by
        rw [← hm, shift, sum_image (shift_injOn i j ℱ)]
        refine sum_lt_sum (fun w hw => ?_) ⟨v, hv, ?_⟩
        · split_ifs with h1
          · exact (height_exch hij hj (h.vec w hw) h1.1).le
          · exact le_rfl
        · rw [ite_eq_left ⟨hl, hn⟩]
          exact height_exch hij hj (h.vec v hv) hl
      obtain ⟨𝒢, h1, h2, h3⟩ := ih _ hlt _ (h.shift hij hj) rfl
      exact ⟨𝒢, h1.trans (card_image_of_injOn (shift_injOn i j ℱ)), h2, h3⟩

end SignedSets
