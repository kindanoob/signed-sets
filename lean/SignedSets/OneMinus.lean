import SignedSets.Shift
import SignedSets.Link

/-!
# The theorem of Frankl and Kupavskii for vectors with exactly one minus

* `ub_small`, `star`: the maximum is `p * C(n - 1, p)` for `2p ≤ n ≤ p²`.
* `ub_big`, `exists_big`: from `n = p²` on, one more position adds exactly `C(n, p)`.

The proof is shorter than the original one. It uses only shifting, double counting and the case of
Katona's theorem in `Shadow.lean`.
-/
open Finset
namespace SignedSets
variable {n p : ℕ} {𝒢 : Finset (ℕ × Finset ℕ)}

theorem exch_plus {i j : ℕ} {S : Finset ℕ} (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    exch i j (i, insert j S) = (j, insert i S) := by
  refine Prod.ext (by simp [exch]) ?_
  ext x
  rw [mem_exch]
  by_cases h1 : x = i
  · subst h1; simp
  · by_cases h2 : x = j
    · subst h2; simp [h1, hi, hj, hij]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]

theorem exch_zero {i j : ℕ} {S : Finset ℕ} (hi : i ∉ S) (hj : j ∉ S) :
    exch i j (i, S) = (j, S) := by
  refine Prod.ext (by simp [exch]) ?_
  ext x
  rw [mem_exch]
  by_cases h1 : x = i
  · subst h1; simp [hi, hj]
  · by_cases h2 : x = j
    · subst h2; simp [hi, hj]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem exch_other {i j m : ℕ} {S : Finset ℕ} (hij : i ≠ j) (hi : i ∉ S) (hj : j ∈ S) (hmi : m ≠ i)
    (hmj : m ≠ j) : exch i j (m, S) = (m, insert i (S.erase j)) := by
  refine Prod.ext (by simp [exch, Equiv.swap_apply_of_ne_of_ne hmi hmj]) ?_
  ext x
  rw [mem_exch]
  by_cases h1 : x = i
  · subst h1; simp [hj]
  · by_cases h2 : x = j
    · subst h2; simp [h1, hi]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]

/-- The plus sets of the members with the minus at the last position `n` and a plus at `i`,
without `i`. -/
def topA (n p : ℕ) (𝒢 : Finset (ℕ × Finset ℕ)) (i : ℕ) : Finset (Finset ℕ) :=
  (((range n).erase i).powersetCard (p - 1)).filter fun S => (n, insert i S) ∈ 𝒢

/-- The plus sets of the members with the minus at `i` and a plus at the last position `n`,
without `n`. -/
def topB (n p : ℕ) (𝒢 : Finset (ℕ × Finset ℕ)) (i : ℕ) : Finset (Finset ℕ) :=
  (((range n).erase i).powersetCard (p - 1)).filter fun S => (i, insert n S) ∈ 𝒢

theorem mem_base {i : ℕ} {S : Finset ℕ} (h : S ∈ ((range n).erase i).powersetCard (p - 1)) :
    (∀ x ∈ S, x < n) ∧ i ∉ S ∧ n ∉ S ∧ #S = p - 1 := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 h
  have h3 : ∀ x ∈ S, x < n := fun x hx => mem_range.1 (mem_erase.1 (h1 hx)).2
  exact ⟨h3, fun h => (mem_erase.1 (h1 h)).1 rfl, fun h => (h3 n h).false, h2⟩

/-- What the shifting gives. -/
structure Shifted (n p : ℕ) (𝒢 : Finset (ℕ × Finset ℕ)) : Prop where
  fam : Fam (n + 1) p 𝒢
  closed : ∀ i j, i < j → j < n + 1 → ∀ v ∈ 𝒢, Low i j v → exch i j v ∈ 𝒢

theorem Shifted.sub (h : Shifted n p 𝒢) {i : ℕ} (hi : i < n) : topB n p 𝒢 i ⊆ topA n p 𝒢 i := by
  intro S hS
  obtain ⟨h1, h2⟩ := mem_filter.1 hS
  obtain ⟨_, a, b, _⟩ := mem_base h1
  refine mem_filter.2 ⟨h1, ?_⟩
  rw [← exch_plus hi.ne a b]
  exact h.closed i n hi (by omega) _ h2 (Or.inl rfl)

theorem Shifted.cross (h : Shifted n p 𝒢) {i : ℕ} : ∀ P ∈ topB n p 𝒢 i, ∀ Q ∈ topA n p 𝒢 i,
    ¬ Disjoint P Q := by
  intro P hP Q hQ hd
  obtain ⟨h1, h2⟩ := mem_filter.1 hP
  obtain ⟨h3, h4⟩ := mem_filter.1 hQ
  obtain ⟨_, a, b, _⟩ := mem_base h1
  obtain ⟨_, c, d, _⟩ := mem_base h3
  have hin : i ≠ n := by
    rintro rfl
    exact (h.fam.vec _ h2).2.2.1 (mem_insert_self _ _)
  refine h.fam.free _ h2 _ h4 ⟨mem_insert_self _ _, mem_insert_self _ _, ?_⟩
  simp only [disjoint_insert_left, disjoint_insert_right, mem_insert, not_or]
  have := hin.symm
  tauto

theorem Shifted.zero (h : Shifted n p 𝒢) {l : ℕ} (hl : 0 < l) :
    ∀ P ∈ topB n p 𝒢 l, 0 ∉ P → ∀ x ∈ P, insert 0 (P.erase x) ∈ topB n p 𝒢 l := by
  intro P hP h0 x hx
  obtain ⟨h1, h2⟩ := mem_filter.1 hP
  obtain ⟨c, a, b, d⟩ := mem_base h1
  have hx0 : 0 < x := Nat.pos_of_ne_zero fun h => h0 (h ▸ hx)
  have hxn := c x hx
  have hlx : l ≠ x := fun h => a (h ▸ hx)
  refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
  · intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact mem_erase.2 ⟨hl.ne, mem_range.2 (by omega)⟩
    · exact (mem_powersetCard.1 h1).1 (mem_erase.1 hy).2
  · rw [card_insert_of_notMem (fun h => h0 (mem_erase.1 h).2), card_erase_of_mem hx, d]
    have := card_pos.2 ⟨x, hx⟩
    omega
  · have h3 := h.closed 0 x hx0 (by omega) _ h2 (Or.inr ⟨by
      simp only [mem_insert, not_or]; exact ⟨by omega, h0⟩, mem_insert_of_mem hx⟩)
    rw [exch_other hx0.ne (by simp only [mem_insert, not_or]; exact ⟨by omega, h0⟩)
      (mem_insert_of_mem hx) hl.ne' hlx, erase_insert_of_ne hxn.ne', Finset.insert_comm] at h3
    exact h3

theorem Shifted.minus (h : Shifted n p 𝒢) {l : ℕ} (hl : 0 < l) (hln : l < n) :
    ∀ P ∈ topB n p 𝒢 0, l ∉ P → P ∈ topB n p 𝒢 l ∧ 0 ∉ P := by
  intro P hP hlP
  obtain ⟨h1, h2⟩ := mem_filter.1 hP
  obtain ⟨c, a, b, d⟩ := mem_base h1
  refine ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, d⟩, ?_⟩, a⟩
  · intro y hy
    exact mem_erase.2 ⟨fun h => hlP (h ▸ hy), mem_range.2 (c y hy)⟩
  · have h3 := h.closed 0 l hl (by omega) _ h2 (Or.inl rfl)
    rwa [exch_zero (by simp only [mem_insert, not_or]; exact ⟨by omega, a⟩)
      (by simp only [mem_insert, not_or]; exact ⟨by omega, hlP⟩)] at h3

theorem sum_topA (h : Fam (n + 1) p 𝒢) :
    ∑ i ∈ range n, #(topA n p 𝒢 i) = p * #(𝒢.filter (·.1 = n)) := by
  have h1 : ∀ i ∈ range n, #(topA n p 𝒢 i) = #((𝒢.filter (·.1 = n)).filter (i ∈ ·.2)) := by
    intro i hi
    apply card_nbij' (fun S => (n, insert i S)) (fun v => v.2.erase i)
    · intro S hS
      simp only [topA, coe_filter, Set.mem_ofPred_eq, mem_filter] at hS ⊢
      exact ⟨⟨hS.2, trivial⟩, mem_insert_self _ _⟩
    · rintro ⟨m, P⟩ hv
      simp only [topA, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_powersetCard] at hv ⊢
      obtain ⟨⟨a, rfl⟩, b⟩ := hv
      obtain ⟨_, c, d, e⟩ := h.vec _ a
      simp only at c d e
      refine ⟨⟨fun x hx => ?_, by rw [card_erase_of_mem b, e]⟩, by rwa [insert_erase b]⟩
      obtain ⟨f, g⟩ := mem_erase.1 hx
      have := mem_range.1 (c g)
      have : x ≠ m := fun h => d (h ▸ g)
      exact mem_erase.2 ⟨f, mem_range.2 (by omega)⟩
    · intro S hS
      exact erase_insert (mem_base (mem_filter.1 hS).1).2.1
    · rintro ⟨m, P⟩ hv
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter] at hv
      obtain ⟨⟨a, rfl⟩, b⟩ := hv
      simp only [insert_erase b]
  rw [sum_congr rfl h1]
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := range n)
    (t := 𝒢.filter (·.1 = n)) (fun i v => i ∈ v.2)
  unfold bipartiteAbove bipartiteBelow at this
  rw [this, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  rintro ⟨m, P⟩ hv
  obtain ⟨a, b⟩ := mem_filter.1 hv
  simp only at b
  subst b
  obtain ⟨_, c, d, e⟩ := h.vec _ a
  simp only at c d e
  rw [← e]
  congr 1
  ext x
  simp only [mem_filter, mem_range]
  refine ⟨fun h => h.2, fun hx => ⟨?_, hx⟩⟩
  have := mem_range.1 (c hx)
  have : x ≠ m := fun h => d (h ▸ hx)
  omega

theorem sum_topB (h : Fam (n + 1) p 𝒢) :
    ∑ i ∈ range n, #(topB n p 𝒢 i) = #(𝒢.filter (n ∈ ·.2)) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range n)]
  · apply sum_congr rfl
    intro i hi
    apply card_nbij' (fun S => (i, insert n S)) (fun v => v.2.erase n)
    · intro S hS
      simp only [topB, coe_filter, Set.mem_ofPred_eq, mem_filter] at hS ⊢
      exact ⟨⟨hS.2, mem_insert_self _ _⟩, trivial⟩
    · rintro ⟨m, P⟩ hv
      simp only [topB, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_powersetCard] at hv ⊢
      obtain ⟨⟨a, b⟩, rfl⟩ := hv
      obtain ⟨_, c, d, e⟩ := h.vec _ a
      simp only at c d e
      refine ⟨⟨fun x hx => ?_, by rw [card_erase_of_mem b, e]⟩, by rwa [insert_erase b]⟩
      obtain ⟨f, g⟩ := mem_erase.1 hx
      have := mem_range.1 (c g)
      exact mem_erase.2 ⟨fun h => d (h ▸ g), mem_range.2 (by omega)⟩
    · intro S hS
      exact erase_insert (mem_base (mem_filter.1 hS).1).2.2.1
    · rintro ⟨m, P⟩ hv
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter] at hv
      obtain ⟨⟨a, b⟩, rfl⟩ := hv
      simp only [insert_erase b]
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq] at hv
    obtain ⟨a, _, d, _⟩ := h.vec _ hv.1
    have : v.1 ≠ n := fun h => d (h ▸ hv.2)
    simp only [coe_range, Set.mem_Iio]
    omega

/-- The members that do not use the last position. -/
theorem rest_fam (h : Fam (n + 1) p 𝒢) : Fam n p (𝒢.filter fun v => v.1 ≠ n ∧ n ∉ v.2) := by
  constructor
  · intro v hv
    obtain ⟨a, b, c⟩ := mem_filter.1 hv
    obtain ⟨d, e, f, g⟩ := h.vec v a
    refine ⟨by omega, fun x hx => ?_, f, g⟩
    have := mem_range.1 (e hx)
    have : x ≠ n := fun h => c (h ▸ hx)
    exact mem_range.2 (by omega)
  · intro v hv w hw
    exact h.free v (mem_filter.1 hv).1 w (mem_filter.1 hw).1

theorem card_three (𝒢 : Finset (ℕ × Finset ℕ)) (n : ℕ) :
    #𝒢 ≤ #(𝒢.filter fun v => v.1 ≠ n ∧ n ∉ v.2) + (#(𝒢.filter (·.1 = n)) + #(𝒢.filter (n ∈ ·.2))) := by
  refine (card_le_card (t := (𝒢.filter fun v => v.1 ≠ n ∧ n ∉ v.2) ∪
    (𝒢.filter (·.1 = n) ∪ 𝒢.filter (n ∈ ·.2))) ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  intro v hv
  simp only [mem_union, mem_filter]
  tauto

theorem card_erase_range {i : ℕ} (hi : i < n) : #((range n).erase i) = n - 1 := by
  rw [card_erase_of_mem (mem_range.2 hi), card_range]

/-- For `n ≥ p²` at most `C(n, p)` members use the last position. -/
theorem Shifted.step_big (h : Shifted n p 𝒢) (hp : 2 ≤ p) (hn : p * p ≤ n) :
    #(𝒢.filter (·.1 = n)) + #(𝒢.filter (n ∈ ·.2)) ≤ n.choose p := by
  have h1 : ∀ i ∈ range n, #(topA n p 𝒢 i) + p * #(topB n p 𝒢 i) ≤ (n - 1).choose (p - 1) := by
    intro i hi
    have hi := mem_range.1 hi
    have := link_big (E := (range n).erase i) (r := p - 1) (c := p) (by omega) (by omega) (by
      rw [card_erase_range hi]
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      have : (q + 1 + 1) * (q + 1 - 1) + 1 = (q + 1) * (q + 1) := by
        rw [Nat.add_sub_cancel]; ring
      omega) (filter_subset _ _) (h.sub hi) h.cross
    rwa [card_erase_range hi] at this
  have h2 := sum_le_sum h1
  rw [sum_add_distrib, ← mul_sum, sum_topA h.fam, sum_topB h.fam, sum_const,
    card_range, smul_eq_mul, ← mul_add] at h2
  have h3 : n * (n - 1).choose (p - 1) = p * n.choose p := by
    have hn' : 0 < n := by nlinarith
    have := Nat.add_one_mul_choose_eq (n - 1) (p - 1)
    rw [show n - 1 + 1 = n by omega, show p - 1 + 1 = p by omega] at this
    rw [this, mul_comm]
  rw [h3] at h2
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- For `2p ≤ n < p²` at most `p * C(n - 1, p - 1)` members use the last position. -/
theorem Shifted.step_small (h : Shifted n p 𝒢) (hp : 3 ≤ p) (h2p : 2 * p ≤ n) (hn : n ≤ p * p) :
    #(𝒢.filter (·.1 = n)) + #(𝒢.filter (n ∈ ·.2)) ≤ p * (n - 1).choose (p - 1) := by
  set u := n - p with hu
  set N₁ := (n - 1).choose (p - 1) with hN₁
  set N₂ := (n - 2).choose (p - 2) with hN₂
  set I := (range n).erase 0 with hI
  have hIc : #I = n - 1 := card_erase_range (by omega)
  have hImem : ∀ l ∈ I, 0 < l ∧ l < n := fun l hl =>
    ⟨Nat.pos_of_ne_zero (mem_erase.1 hl).1, mem_range.1 (mem_erase.1 hl).2⟩
  have hup : u ≤ p * (p - 1) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have : (q + 1) * (q + 1) = (q + 1) * q + (q + 1) := by ring
    rw [Nat.add_sub_cancel]; omega
  have h1 : ∀ l ∈ I, u * (#(topA n p 𝒢 l) + p * #(topB n p 𝒢 l))
      + p * #((topB n p 𝒢 l).filter (0 ∉ ·)) ≤ u * ((p + 1) * N₂) := by
    intro l hl
    obtain ⟨hl0, hln⟩ := hImem l hl
    have hin : 0 ∈ (range n).erase l := mem_erase.2 ⟨hl0.ne, mem_range.2 (by omega)⟩
    have hc : #(((range n).erase l).erase 0) = n - 2 := by
      rw [card_erase_of_mem hin, card_erase_range hln]; omega
    have := link_small (E := ((range n).erase l).erase 0) (z := 0) (p := p) (u := u)
      (A := topA n p 𝒢 l) (B := topB n p 𝒢 l) hp (notMem_erase _ _) (by omega) (by omega) hup
      (by rw [insert_erase hin]; exact filter_subset _ _) (h.sub hln) h.cross (h.zero hl0)
    rwa [hc] at this
  -- the sets with the minus at the first position are paid by the others
  have h2 : u * #(topB n p 𝒢 0) ≤ ∑ l ∈ I, #((topB n p 𝒢 l).filter (0 ∉ ·)) := by
    have e1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := I)
      (t := topB n p 𝒢 0) (fun l P => l ∉ P)
    unfold bipartiteAbove bipartiteBelow at e1
    have e2 : ∑ P ∈ topB n p 𝒢 0, #(I.filter (· ∉ P)) = u * #(topB n p 𝒢 0) := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro P hP
      have a := mem_powersetCard.1 (mem_filter.1 hP).1
      have : I.filter (· ∉ P) = I \ P := by ext x; simp
      rw [this, card_sdiff_of_subset a.1, hIc, a.2]; omega
    rw [← e2, ← e1]
    apply sum_le_sum
    intro l hl
    apply card_le_card
    intro P hP
    obtain ⟨a, b⟩ := mem_filter.1 hP
    exact mem_filter.2 (h.minus (hImem l hl).1 (hImem l hl).2 P a b)
  have h3 := sum_le_sum h1
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, hIc, smul_eq_mul, sum_add_distrib,
    ← mul_sum] at h3
  have hSA := sum_topA h.fam
  have hSB := sum_topB h.fam
  have h0 : 0 ∈ range n := mem_range.2 (by omega)
  rw [← add_sum_erase _ _ h0, ← hI] at hSA hSB
  have h4 : #(topA n p 𝒢 0) ≤ N₁ := by
    rw [hN₁, ← card_erase_range (n := n) (i := 0) (by omega), ← card_powersetCard]
    exact card_filter_le _ _
  set a := ∑ l ∈ I, #(topA n p 𝒢 l)
  set b := ∑ l ∈ I, #(topB n p 𝒢 l)
  set a₀ := #(topA n p 𝒢 0)
  set b₀ := #(topB n p 𝒢 0)
  have h5 : u * (a + p * b + p * b₀) ≤ u * ((n - 1) * ((p + 1) * N₂)) := by
    have := Nat.mul_le_mul_left p h2
    calc u * (a + p * b + p * b₀) = u * (a + p * b) + p * (u * b₀) := by ring
      _ ≤ _ := (Nat.add_le_add_left this _).trans h3
      _ = _ := by ring
  have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
  have h7 : (n - 1) * N₂ = (p - 1) * N₁ := by
    have := Nat.add_one_mul_choose_eq (n - 2) (p - 2)
    rw [show n - 2 + 1 = n - 1 by omega, show p - 2 + 1 = p - 1 by omega] at this
    rw [hN₂, this, mul_comm]
  have h8 : (n - 1) * ((p + 1) * N₂) + N₁ = p * (p * N₁) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h7
    calc (n - 1) * ((q + 1 + 1) * N₂) + N₁ = (q + 2) * ((n - 1) * N₂) + N₁ := by ring
      _ = _ := by rw [h7]; ring
  refine Nat.le_of_mul_le_mul_left (?_ : p * _ ≤ p * _) (show 0 < p by omega)
  rw [mul_add, ← hSA, ← hSB, mul_add, ← h8]
  omega

/-- All vectors. -/
def allVec (n p : ℕ) : Finset (ℕ × Finset ℕ) :=
  (range n ×ˢ (range n).powersetCard p).filter fun v => v.1 ∉ v.2

theorem mem_allVec {v : ℕ × Finset ℕ} : v ∈ allVec n p ↔ IsVec n p v := by
  simp only [allVec, mem_filter, mem_product, mem_range, mem_powersetCard, IsVec]
  tauto

theorem card_allVec (n p : ℕ) : #(allVec n p) = n * (n - 1).choose p := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range n)]
  · rw [sum_congr rfl (g := fun _ => (n - 1).choose p), sum_const, card_range, smul_eq_mul]
    intro i hi
    rw [← card_erase_range (mem_range.1 hi), ← card_powersetCard]
    apply card_nbij' Prod.snd (fun S => (i, S))
    · rintro ⟨m, P⟩ hv
      simp only [coe_filter, Set.mem_ofPred_eq, mem_allVec, mem_coe, mem_powersetCard] at hv ⊢
      obtain ⟨⟨_, a, b, c⟩, rfl⟩ := hv
      exact ⟨fun x hx => mem_erase.2 ⟨fun h => b (h ▸ hx), a hx⟩, c⟩
    · intro S hS
      simp only [coe_filter, Set.mem_ofPred_eq, mem_allVec, mem_coe, mem_powersetCard] at hS ⊢
      exact ⟨⟨mem_range.1 hi, hS.1.trans (erase_subset _ _),
        fun h => (mem_erase.1 (hS.1 h)).1 rfl, hS.2⟩, trivial⟩
    · rintro ⟨m, P⟩ hv
      simp only [coe_filter, Set.mem_ofPred_eq] at hv
      rw [← hv.2]
    · intro S _; rfl
  · intro v hv
    exact mem_coe.2 (mem_range.2 (mem_allVec.1 (mem_coe.1 hv)).1)

/-- For `n = 2p` at most half of all vectors. -/
theorem ub_base (hp : 1 ≤ p) {ℱ : Finset (ℕ × Finset ℕ)} (h : Fam (2 * p) p ℱ) :
    #ℱ ≤ p * (2 * p - 1).choose p := by
  have hsub : ℱ ⊆ allVec (2 * p) p := fun v hv => mem_allVec.2 (h.vec v hv)
  have hcomp : ∀ v w, IsVec (2 * p) p v → IsVec (2 * p) p w → Conf v w →
      w.2 = range (2 * p) \ v.2 := by
    intro v w hv hw hc
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_sdiff.2 ⟨hw.2.1 hx, disjoint_right.1 hc.2.2 hx⟩
    · rw [card_sdiff_of_subset hv.2.1, card_range, hv.2.2.2, hw.2.2.2]; omega
  have hcount : #ℱ * p ≤ #(allVec (2 * p) p \ ℱ) * p := by
    classical
    apply card_mul_le_card_mul Conf
    · intro v hv
      have hv' := h.vec v hv
      have hinj : #(v.2.image fun j => (j, range (2 * p) \ v.2)) = p := by
        rw [card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, hv'.2.2.2]
      refine hinj.ge.trans (card_le_card ?_)
      intro w hw
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
      have hc : Conf v (j, range (2 * p) \ v.2) :=
        ⟨mem_sdiff.2 ⟨mem_range.2 hv'.1, hv'.2.2.1⟩, hj, disjoint_sdiff⟩
      refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_allVec.2 ⟨mem_range.1 (hv'.2.1 hj), sdiff_subset, ?_, ?_⟩,
        fun hin => h.free v hv _ hin hc⟩, hc⟩
      · simp [hj]
      · rw [card_sdiff_of_subset hv'.2.1, card_range, hv'.2.2.2]; omega
    · intro w hw
      have hw' := mem_allVec.1 (mem_sdiff.1 hw).1
      have hinj : #(w.2.image fun j => (j, range (2 * p) \ w.2)) = p := by
        rw [card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, hw'.2.2.2]
      refine (card_le_card ?_).trans hinj.le
      intro v hv
      obtain ⟨a, b⟩ := mem_filter.1 hv
      exact mem_image.2 ⟨v.1, b.1, Prod.ext rfl (hcomp w v hw' (h.vec v a) b.symm).symm⟩
  have h1 := Nat.le_of_mul_le_mul_right hcount hp
  have h2 := card_sdiff_add_card_eq_card hsub
  rw [card_allVec, mul_assoc] at h2
  omega

theorem shifted_of {ℱ : Finset (ℕ × Finset ℕ)} (h : Fam (n + 1) p ℱ) :
    ∃ 𝒢, #𝒢 = #ℱ ∧ Shifted n p 𝒢 := by
  obtain ⟨𝒢, a, b, c⟩ := exists_shifted ℱ h
  exact ⟨𝒢, a, b, c⟩

/-- Upper bound for `2p ≤ n ≤ p²`. -/
theorem ub_small (hp : 2 ≤ p) (h2p : 2 * p ≤ n) : n ≤ p * p →
    ∀ ℱ, Fam n p ℱ → #ℱ ≤ p * (n - 1).choose p := by
  induction n, h2p using Nat.le_induction with
  | base => intro _ ℱ h; exact ub_base (by omega) h
  | succ n h2p ih =>
    intro hn ℱ h
    have hp3 : 3 ≤ p := by
      by_contra hcon
      have : p = 2 := by omega
      subst this; omega
    obtain ⟨𝒢, e, h𝒢⟩ := shifted_of h
    rw [← e]
    have h1 := ih (by omega) _ (rest_fam h𝒢.fam)
    have h2 := h𝒢.step_small hp3 h2p (by omega)
    have h3 : n.choose p = (n - 1).choose (p - 1) + (n - 1).choose p := by
      have := Nat.choose_succ_succ' (n - 1) (p - 1)
      rwa [show n - 1 + 1 = n by omega, show p - 1 + 1 = p by omega] at this
    rw [Nat.add_sub_cancel, h3, mul_add]
    have := card_three 𝒢 n
    omega

/-- Upper bound for `n ≥ p²`. -/
theorem ub_big (hp : 2 ≤ p) (hn : p * p ≤ n) : ∀ ℱ, Fam n p ℱ →
    #ℱ + (p * p).choose (p + 1) ≤ p * (p * p - 1).choose p + n.choose (p + 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro ℱ h
    have := ub_small hp (Nat.mul_le_mul_right _ hp) le_rfl ℱ h
    omega
  | succ n hn ih =>
    intro ℱ h
    obtain ⟨𝒢, e, h𝒢⟩ := shifted_of h
    rw [← e]
    have h1 := ih _ (rest_fam h𝒢.fam)
    have h2 := h𝒢.step_big hp hn
    have h3 := Nat.choose_succ_succ' n p
    have := card_three 𝒢 n
    omega

/-- The family of all vectors with a plus at the first position. -/
theorem star (hp : 1 ≤ p) (hn : 2 ≤ n) : ∃ ℱ, Fam n p ℱ ∧ #ℱ = p * (n - 1).choose p := by
  refine ⟨(allVec n p).filter (0 ∈ ·.2), ⟨fun v hv => mem_allVec.1 (mem_filter.1 hv).1, ?_⟩, ?_⟩
  · intro v hv w hw hc
    exact disjoint_left.1 hc.2.2 (mem_filter.1 hv).2 (mem_filter.1 hw).2
  · have h1 := card_filter_add_card_filter_not (s := allVec n p) (0 ∈ ·.2)
    -- those without a plus at the first position: the minus is there, or both are elsewhere
    have h2 : #((allVec n p).filter (0 ∈ ·.2)) = (n - 1) * (n - 2).choose (p - 1) := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := (range n).erase 0)]
      · rw [sum_congr rfl (g := fun _ => (n - 2).choose (p - 1)), sum_const,
          card_erase_range (by omega), smul_eq_mul]
        intro i hi
        obtain ⟨hi0, hin⟩ := mem_erase.1 hi
        have hin := mem_range.1 hin
        have h0 : 0 ∈ (range n).erase i := mem_erase.2 ⟨Ne.symm hi0, mem_range.2 (by omega)⟩
        have hc : #(((range n).erase i).erase 0) = n - 2 := by
          rw [card_erase_of_mem h0, card_erase_range hin]; omega
        rw [← hc, ← card_powersetCard]
        apply card_nbij' (fun v => v.2.erase 0) (fun S => (i, insert 0 S))
        · rintro ⟨m, P⟩ hv
          simp only [coe_filter, Set.mem_ofPred_eq, mem_allVec, mem_filter, mem_coe,
            mem_powersetCard] at hv ⊢
          obtain ⟨⟨⟨_, a, b, c⟩, d⟩, rfl⟩ := hv
          refine ⟨fun x hx => ?_, by rw [card_erase_of_mem d]; simp only at c; rw [c]⟩
          obtain ⟨e, f⟩ := mem_erase.1 hx
          exact mem_erase.2 ⟨e, mem_erase.2 ⟨fun h => b (h ▸ f), a f⟩⟩
        · intro S hS
          simp only [coe_filter, Set.mem_ofPred_eq, mem_allVec, mem_filter, mem_coe,
            mem_powersetCard] at hS ⊢
          have hS0 : 0 ∉ S := fun h => (mem_erase.1 (hS.1 h)).1 rfl
          refine ⟨⟨⟨hin, ?_, ?_, ?_⟩, mem_insert_self _ _⟩, trivial⟩
          · exact insert_subset (mem_range.2 (by omega))
              (hS.1.trans ((erase_subset _ _).trans (erase_subset _ _)))
          · simp only [mem_insert, not_or]
            exact ⟨hi0, fun h => (mem_erase.1 (mem_erase.1 (hS.1 h)).2).1 rfl⟩
          · simp only; rw [card_insert_of_notMem hS0, hS.2]; omega
        · rintro ⟨m, P⟩ hv
          simp only [coe_filter, Set.mem_ofPred_eq, mem_filter] at hv
          simp only [insert_erase hv.1.2, ← hv.2]
        · intro S hS
          exact erase_insert fun h => (mem_erase.1 ((mem_powersetCard.1 hS).1 h)).1 rfl
      · intro v hv
        simp only [coe_filter, Set.mem_ofPred_eq, mem_allVec] at hv
        exact mem_coe.2 (mem_erase.2 ⟨fun h => hv.1.2.2.1 (h ▸ hv.2), mem_range.2 hv.1.1⟩)
    rw [h2]
    have := Nat.add_one_mul_choose_eq (n - 2) (p - 1)
    rw [show n - 2 + 1 = n - 1 by omega, show p - 1 + 1 = p by omega] at this
    rw [this, mul_comm]

/-- The construction for `n ≥ p²`. -/
theorem exists_big (hp : 2 ≤ p) (hn : p * p ≤ n) : ∃ ℱ, Fam n p ℱ ∧
    #ℱ + (p * p).choose (p + 1) = p * (p * p - 1).choose p + n.choose (p + 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨ℱ, h1, h2⟩ := star (p := p) (n := p * p) (by omega) (by nlinarith)
    exact ⟨ℱ, h1, by rw [h2]⟩
  | succ n hn ih =>
    obtain ⟨ℱ, h1, h2⟩ := ih
    set 𝒩 := ((range n).powersetCard p).image fun P => (n, P) with h𝒩
    have hN : ∀ v ∈ 𝒩, v.1 = n ∧ v.2 ⊆ range n ∧ #v.2 = p := by
      intro v hv
      obtain ⟨P, hP, rfl⟩ := mem_image.1 hv
      exact ⟨rfl, mem_powersetCard.1 hP⟩
    have hd : Disjoint ℱ 𝒩 := by
      rw [disjoint_left]
      intro v hv hv'
      have := (h1.vec v hv).1
      have := (hN v hv').1
      omega
    have hr : ∀ v ∈ ℱ ∪ 𝒩, v.2 ⊆ range n := by
      intro v hv
      rcases mem_union.1 hv with h | h
      · exact (h1.vec v h).2.1
      · exact (hN v h).2.1
    refine ⟨ℱ ∪ 𝒩, ⟨?_, ?_⟩, ?_⟩
    · intro v hv
      rcases mem_union.1 hv with h | h
      · obtain ⟨a, b, c, d⟩ := h1.vec v h
        exact ⟨by omega, b.trans (range_mono (by omega)), c, d⟩
      · obtain ⟨a, b, c⟩ := hN v h
        exact ⟨by omega, b.trans (range_mono (by omega)),
          fun h => by have := mem_range.1 (b h); omega, c⟩
    · intro v hv w hw hc
      rcases mem_union.1 hv with h | h
      · rcases mem_union.1 hw with h' | h'
        · exact h1.free v h w h' hc
        · have := mem_range.1 (hr v hv hc.2.1)
          have := (hN w h').1
          omega
      · have := mem_range.1 (hr w hw hc.1)
        have := (hN v h).1
        omega
    · rw [card_union_of_disjoint hd, h𝒩, card_image_of_injective _ fun a b h => (Prod.mk.inj h).2,
        card_powersetCard, card_range]
      have := Nat.choose_succ_succ' n p
      omega

end SignedSets
