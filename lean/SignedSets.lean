import SignedSets.Main
import SignedSets.Exact
import SignedSets.Triples

/-!
# The theorems

The definitions of `J`, `K` and `g` are in `SignedSets/Statement.lean`.
-/
open Finset
namespace SignedSets

/-- Theorem 1 for even `D = 2d < k`. -/
theorem theorem_even {n k d : ℕ} (hd : 1 ≤ d) (hdk : 2 * d < k) (hn : k * 2 ^ (2 * k + 1) ≤ n) :
    J n k (2 * d) = (∑ j ∈ range d, k.choose j) * n.choose k + g n (k - d) d ∧
    K n k (2 * d) = (∑ j ∈ range d, k.choose j) * n.choose k + g n (k - d) d := by
  obtain ⟨G, h1, h2, h3⟩ := upper (n := n) (D := 2 * d) (by omega) hdk hn
  have h4 := middle_le_g h1 h2
  have h5 := low_add_g_le_K (n := n) (k := k) (d := d) (by omega)
  have h6 := K_le_J n k (2 * d)
  rw [low_even] at h3 h5
  omega

/-- Theorem 1 for odd `D = 2d + 1 < k`. -/
theorem theorem_odd {n k d : ℕ} (hdk : 2 * d + 1 < k) (hn : k * 2 ^ (2 * k + 1) ≤ n) :
    J n k (2 * d + 1) = (∑ j ∈ range (d + 1), k.choose j) * n.choose k ∧
    K n k (2 * d + 1) = (∑ j ∈ range (d + 1), k.choose j) * n.choose k := by
  obtain ⟨G, h1, h2, h3⟩ := upper (n := n) (D := 2 * d + 1) (by omega) hdk hn
  have h4 : ∑ T ∈ univ.powersetCard k, #(middle (2 * d + 1) G T) = 0 := by
    apply sum_eq_zero
    intro T _
    rw [card_eq_zero, middle, filter_eq_empty_iff]
    intro X _; omega
  have h5 := low_le_K (n := n) (k := k) (D := 2 * d + 1)
  have h6 := K_le_J n k (2 * d + 1)
  rw [low_odd] at h3 h5
  omega

/-- Theorem 1 for `D = k`. Here every `n` is allowed. -/
theorem theorem_full {n k : ℕ} (hk : 1 ≤ k) :
    J n k k = 2 ^ (k - 1) * n.choose k ∧ K n k k = 2 ^ (k - 1) * n.choose k := by
  have h1 := J_self_le (n := n) hk
  have h2 := le_K_self (n := n) hk
  have h3 := K_le_J n k k
  omega

/-- **Theorem 1**: forbidding only the product `-D` allows exactly as many signed `k`-sets as
forbidding all products `≤ -D`. -/
theorem J_eq_K {n k D : ℕ} (hD : 1 ≤ D) (hDk : D ≤ k) (hn : k * 2 ^ (2 * k + 1) ≤ n) :
    J n k D = K n k D := by
  rcases hDk.eq_or_lt with rfl | hlt
  · rw [(theorem_full hD).1, (theorem_full hD).2]
  · rcases Nat.even_or_odd' D with ⟨d, rfl | rfl⟩
    · have h := theorem_even (n := n) (by omega) hlt hn
      rw [h.1, h.2]
    · have h := theorem_odd (n := n) hlt hn
      rw [h.1, h.2]

/-- **Corollary 3**: the exact number for `D = 2`. -/
theorem J_two {n k : ℕ} (hk : 3 ≤ k) (hn : k * 2 ^ (2 * k + 1) ≤ n) :
    (J n k 2 : ℚ) = 2 * n.choose k + (k - 1) / k * (k ^ 2 - 2 * k).choose (k - 1) := by
  have h := (theorem_even (n := n) (d := 1) le_rfl (by omega) hn).1
  rw [mul_one, sum_range_one, Nat.choose_zero_right, one_mul] at h
  have h2k : k < 2 ^ (2 * k + 1) := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    exact this.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  have hg := g_closed (n := n) (p := p) (by omega) (by nlinarith)
  have e : (p + 1) ^ 2 - 2 * (p + 1) = p ^ 2 - 1 := by
    have : (p + 1) ^ 2 = p ^ 2 + 2 * p + 1 := by ring
    omega
  rw [Nat.add_sub_cancel] at h
  rw [e, h, Nat.add_sub_cancel]
  push_cast
  rw [hg]
  ring

/-- **Theorem 4**: signed triples without the product `-2`, for every number of positions. -/
theorem triples : J 3 3 2 = 8 ∧ J 4 3 2 = 12 ∧ J 5 3 2 = 24 ∧
    ∀ n, 6 ≤ n → J n 3 2 = 2 * n.choose 3 + 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm _ three_ge
    obtain ⟨G, h, e⟩ := exists_tri 3
    rw [e]
    have := sum_le_card_nsmul (tri 3) (fun T => #(G T)) 8 fun T hT => h.card_le (mem_tri.1 hT)
    rwa [card_tri] at this
  · apply le_antisymm _ (plus_le (0 : Fin 4))
    obtain ⟨G, h, e⟩ := exists_tri 4
    rw [e]; exact four h
  · apply le_antisymm _ (plus_le (0 : Fin 5))
    obtain ⟨G, h, e⟩ := exists_tri 5
    rw [e]; exact five h
  · intro n hn
    apply le_antisymm
    · obtain ⟨G, h, e⟩ := exists_tri n
      rw [e]; exact triples_upper hn h
    · have h1 := low_add_g_le_K (n := n) (k := 3) (d := 1) (by omega)
      have h2 := K_le_J n 3 2
      have h3 := g_two (n := n) (by omega)
      rw [low_even, sum_range_one, Nat.choose_zero_right, one_mul] at h1
      norm_num at h1
      omega

end SignedSets

#print axioms SignedSets.J_eq_K
#print axioms SignedSets.theorem_even
#print axioms SignedSets.theorem_odd
#print axioms SignedSets.theorem_full
#print axioms SignedSets.g_small
#print axioms SignedSets.g_succ
#print axioms SignedSets.J_two
#print axioms SignedSets.triples
