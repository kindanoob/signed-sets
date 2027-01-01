import SignedSets.Main
import SignedSets.OneMinus

/-!
# The exact values of `g n p 1`
-/
open Finset Matrix
namespace SignedSets
variable {n p : ℕ}

/-- The entry at `x` of the vector with a minus at `v.1` and pluses at `v.2`. -/
def entry (v : ℕ × Finset ℕ) (x : ℕ) : ℤ := if x = v.1 then -1 else if x ∈ v.2 then 1 else 0

/-- The vector that belongs to a pair. -/
def ofPair (n : ℕ) (v : ℕ × Finset ℕ) : Fin n → ℤ := fun x => entry v x

/-- The pair that belongs to a vector with one minus. -/
def toPair (v : Fin n → ℤ) : ℕ × Finset ℕ :=
  (∑ x ∈ univ.filter (fun x => v x = -1), x.val, (univ.filter fun x => v x = 1).image Fin.val)

theorem dot_ofPair {v w : ℕ × Finset ℕ} (hv : IsVec n p v) (hw : IsVec n p w) :
    ofPair n v ⬝ᵥ ofPair n w = -(2 * (1 : ℕ)) ↔ Conf v w := by
  obtain ⟨a1, a2, a3, _⟩ := hv
  obtain ⟨b1, b2, b3, _⟩ := hw
  have h1 : ofPair n v ⬝ᵥ ofPair n w = ∑ x ∈ range n, entry v x * entry w x := by
    rw [sum_range]; rfl
  have h2 : ∀ x ∈ range n, entry v x * entry w x = (if x = v.1 then (if v.1 = w.1 then 1 else 0) else 0)
      + (if x ∈ v.2 ∩ w.2 then 1 else 0) - (if x = v.1 then (if v.1 ∈ w.2 then 1 else 0) else 0)
      - (if x = w.1 then (if w.1 ∈ v.2 then 1 else 0) else 0) := by
    intro x _
    unfold entry
    by_cases c1 : x = v.1
    · by_cases c2 : x = w.1
      · have : v.1 = w.1 := c1 ▸ c2
        have a3' : w.1 ∉ v.2 := this ▸ a3
        simp [c1, this, b3, a3']
      · have : ¬ v.1 = w.1 := fun h => c2 (c1.trans h)
        subst c1
        by_cases c3 : v.1 ∈ w.2 <;> simp [this, a3, c3]
    · by_cases c2 : x = w.1
      · have : ¬ w.1 = v.1 := fun h => c1 (c2.trans h)
        subst c2
        by_cases c3 : w.1 ∈ v.2 <;> simp [this, b3, c3]
      · by_cases c3 : x ∈ v.2 <;> by_cases c4 : x ∈ w.2 <;> simp [c1, c2, c3, c4]
  have h3 : (range n).filter (· ∈ v.2 ∩ w.2) = v.2 ∩ w.2 := by
    ext x
    simp only [mem_filter, mem_inter]
    exact ⟨fun h => h.2, fun h => ⟨a2 h.1, h⟩⟩
  have hv1 : v.1 ∈ range n := mem_range.2 a1
  have hw1 : w.1 ∈ range n := mem_range.2 b1
  rw [h1, sum_congr rfl h2, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_boole, h3,
    sum_ite_eq' _ _ _, sum_ite_eq' _ _ _, sum_ite_eq' _ _ _]
  simp only [hv1, hw1, ite_true]
  unfold Conf
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
  generalize #(v.2 ∩ w.2) = c
  by_cases c0 : v.1 = w.1
  · have : v.1 ∉ w.2 := c0 ▸ b3
    have : w.1 ∉ v.2 := c0 ▸ a3
    simp [*]
    omega
  · by_cases c1 : v.1 ∈ w.2 <;> by_cases c2 : w.1 ∈ v.2 <;> simp [c0, c1, c2] <;> omega

theorem ofPair_inj {v w : ℕ × Finset ℕ} (hv : IsVec n p v) (hw : IsVec n p w)
    (h : ofPair n v = ofPair n w) : v = w := by
  have h1 : ∀ x < n, entry v x = entry w x := fun x hx => congrFun h ⟨x, hx⟩
  have e : v.1 = w.1 := by
    have := h1 v.1 hv.1
    unfold entry at this
    by_contra hc
    split_ifs at this <;> simp_all
  refine Prod.ext e ?_
  ext x
  by_cases hx : x < n
  · have h2 := h1 x hx
    unfold entry at h2
    by_cases hxv : x = v.1
    · have hxw : x = w.1 := hxv.trans e
      exact iff_of_false (hxv ▸ hv.2.2.1) (hxw ▸ hw.2.2.1)
    · have hxw : ¬ x = w.1 := fun h => hxv (h.trans e.symm)
      simp only [hxv, hxw, ite_false] at h2
      by_cases c1 : x ∈ v.2 <;> by_cases c2 : x ∈ w.2 <;> simp_all
  · exact iff_of_false (fun h => hx (mem_range.1 (hv.2.1 h))) (fun h => hx (mem_range.1 (hw.2.1 h)))

theorem ofPair_spec {v : ℕ × Finset ℕ} (hv : IsVec n p v) :
    (∀ i, ofPair n v i = -1 ∨ ofPair n v i = 0 ∨ ofPair n v i = 1) ∧
      #{i | ofPair n v i = 1} = p ∧ #{i | ofPair n v i = -1} = 1 := by
  obtain ⟨a1, a2, a3, a4⟩ := hv
  refine ⟨fun i => ?_, ?_, ?_⟩
  · unfold ofPair entry; split_ifs <;> simp
  · rw [← a4]
    apply card_nbij (fun x => x.val)
    · intro x hx
      have hx := (mem_filter.1 (mem_coe.1 hx)).2
      simp only [ofPair, entry] at hx
      split_ifs at hx with c1 c2
      · exact c2
      · norm_num at hx
    · intro x _ y _ h; exact Fin.ext h
    · intro x hx
      have hx : x ∈ v.2 := hx
      have hne : x ≠ v.1 := fun h => a3 (h ▸ hx)
      exact ⟨⟨x, mem_range.1 (a2 hx)⟩, mem_coe.2 (mem_filter.2
        ⟨mem_univ _, by simp [ofPair, entry, hne, hx]⟩), rfl⟩
  · rw [card_eq_one]
    refine ⟨⟨v.1, a1⟩, ?_⟩
    ext x
    rw [mem_filter, mem_singleton, Fin.ext_iff]
    simp only [mem_univ, true_and, ofPair, entry]
    split_ifs with c1 c2 <;> simp [c1]

theorem toPair_spec {v : Fin n → ℤ} (h : (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧
    #{i | v i = 1} = p ∧ #{i | v i = -1} = 1) : IsVec n p (toPair v) ∧ ofPair n (toPair v) = v := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨m, hm⟩ := card_eq_one.1 h3
  have hm1 : ∀ x, v x = -1 ↔ x = m := by
    intro x
    have := congrArg (x ∈ ·) hm
    simpa using this
  have e : toPair v = (m.val, (univ.filter fun x => v x = 1).image Fin.val) := by
    unfold toPair; rw [hm, sum_singleton]
  have hmem : ∀ x : Fin n, x.val ∈ (univ.filter fun x => v x = 1).image Fin.val ↔ v x = 1 := by
    intro x
    simp only [mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨y, a, b⟩ => Fin.ext b ▸ a, fun h => ⟨x, h, rfl⟩⟩
  rw [e]
  refine ⟨⟨m.isLt, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.1 hx
    exact mem_range.2 y.isLt
  · simp only
    rw [hmem, (hm1 m).2 rfl]; norm_num
  · simp only
    rw [card_image_of_injective _ Fin.val_injective, h2]
  · funext x
    unfold ofPair entry
    simp only [hmem, ← Fin.ext_iff, ← hm1]
    rcases h1 x with h | h | h <;> simp [h]

/-- A bound for all families of pairs is a bound for `g`. -/
theorem g_le {M : ℕ} (h : ∀ ℱ, Fam n p ℱ → #ℱ ≤ M) : g n p 1 ≤ M := by
  obtain ⟨F, h1, h2, h3⟩ := g_spec n p 1
  rw [← h1]
  have hinj : #(F.image toPair) = #F := by
    apply card_image_of_injOn
    intro v hv w hw e
    rw [← (toPair_spec (h2 v hv)).2, ← (toPair_spec (h2 w hw)).2, e]
  rw [← hinj]
  apply h
  constructor
  · intro v hv
    obtain ⟨v, hv₀, rfl⟩ := mem_image.1 hv
    exact (toPair_spec (h2 v hv₀)).1
  · intro v hv w hw hc
    obtain ⟨v, hv₀, rfl⟩ := mem_image.1 hv
    obtain ⟨w, hw₀, rfl⟩ := mem_image.1 hw
    obtain ⟨a1, a2⟩ := toPair_spec (h2 v hv₀)
    obtain ⟨b1, b2⟩ := toPair_spec (h2 w hw₀)
    have hd := (dot_ofPair a1 b1).2 hc
    rw [a2, b2] at hd
    refine h3 v hv₀ w hw₀ (fun he => ?_) hd
    rw [he] at hd
    have := dot_self_nonneg w
    norm_num at hd
    omega

theorem le_g_of_fam {ℱ : Finset (ℕ × Finset ℕ)} (h : Fam n p ℱ) : #ℱ ≤ g n p 1 := by
  have hinj : #(ℱ.image (ofPair n)) = #ℱ := by
    apply card_image_of_injOn
    intro v hv w hw e
    exact ofPair_inj (h.vec v hv) (h.vec w hw) e
  rw [← hinj]
  apply le_g
  · intro v hv
    obtain ⟨v, hv₀, rfl⟩ := mem_image.1 hv
    exact ofPair_spec (h.vec v hv₀)
  · intro v hv w hw _ hd
    obtain ⟨v, hv₀, rfl⟩ := mem_image.1 hv
    obtain ⟨w, hw₀, rfl⟩ := mem_image.1 hw
    exact h.free v hv₀ w hw₀ ((dot_ofPair (h.vec v hv₀) (h.vec w hw₀)).1 hd)

/-- Frankl and Kupavskii, `2p ≤ n ≤ p²`. -/
theorem g_small (hp : 2 ≤ p) (h1 : 2 * p ≤ n) (h2 : n ≤ p ^ 2) :
    g n p 1 = p * (n - 1).choose p := by
  rw [pow_two] at h2
  apply le_antisymm (g_le (ub_small hp h1 h2))
  obtain ⟨ℱ, a, b⟩ := star (p := p) (n := n) (by omega) (by omega)
  rw [← b]; exact le_g_of_fam a

/-- Frankl and Kupavskii, `n ≥ p²`, as one formula. -/
theorem g_big (hp : 2 ≤ p) (h : p ^ 2 ≤ n) :
    g n p 1 + (p ^ 2).choose (p + 1) = p * (p ^ 2 - 1).choose p + n.choose (p + 1) := by
  rw [pow_two] at h ⊢
  apply le_antisymm
  · obtain ⟨ℱ₀, a, b⟩ := exists_big hp h
    have := g_le (n := n) (p := p)
      (M := p * (p * p - 1).choose p + n.choose (p + 1) - (p * p).choose (p + 1))
      fun ℱ hℱ => by have := ub_big hp h ℱ hℱ; omega
    omega
  · obtain ⟨ℱ, a, b⟩ := exists_big hp h
    have := le_g_of_fam a
    omega

/-- Frankl and Kupavskii, `n ≥ p²`: one more position adds `C(n, p)`. -/
theorem g_succ (hp : 2 ≤ p) (h : p ^ 2 ≤ n) : g (n + 1) p 1 = g n p 1 + n.choose p := by
  have h1 := g_big hp h
  have h2 := g_big (n := n + 1) hp (by omega)
  have := Nat.choose_succ_succ' n p
  omega

/-- The case `p = 2`. -/
theorem g_two (h : 4 ≤ n) : g n 2 1 = n.choose 3 + 2 := by
  have : g n 2 1 + (2 ^ 2).choose (2 + 1) = 2 * (2 ^ 2 - 1).choose 2 + n.choose 3 :=
    g_big (n := n) (p := 2) le_rfl h
  have c1 : (2 ^ 2).choose (2 + 1) = 4 := rfl
  have c2 : 2 * (2 ^ 2 - 1).choose 2 = 6 := rfl
  rw [c1, c2] at this
  omega

/-- The constant in the formula for `D = 2`. -/
theorem g_closed (hp : 2 ≤ p) (h : p ^ 2 ≤ n) :
    (g n p 1 : ℚ) = n.choose (p + 1) + p / (p + 1) * (p ^ 2 - 1).choose p := by
  have h1 := g_big hp h
  have h2 : p ^ 2 * (p ^ 2 - 1).choose p = (p ^ 2).choose (p + 1) * (p + 1) := by
    have h0 : 0 < p ^ 2 := by positivity
    have := Nat.add_one_mul_choose_eq (p ^ 2 - 1) p
    rwa [Nat.sub_add_cancel h0] at this
  have h1' : (g n p 1 : ℚ) + (p ^ 2).choose (p + 1)
      = p * (p ^ 2 - 1).choose p + n.choose (p + 1) := by exact_mod_cast h1
  have h2' : (p : ℚ) ^ 2 * (p ^ 2 - 1).choose p = (p ^ 2).choose (p + 1) * (p + 1) := by
    exact_mod_cast h2
  have hp' : (p : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination (p + 1 : ℚ) * h1' + h2'

end SignedSets
