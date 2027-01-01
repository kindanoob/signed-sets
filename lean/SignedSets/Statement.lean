import SignedSets.Imports

/-!
# What is proved

These are all definitions that the theorems use.

A vector is a function `v : Fin n → ℤ`. The scalar product of `v` and `w` is written `v ⬝ᵥ w`.
-/
open Finset Matrix
namespace SignedSets

/-- `v` is a signed `k`-set: all entries are `-1`, `0` or `1`, and exactly `k` of them are not `0`. -/
def IsSigned {n : ℕ} (k : ℕ) (v : Fin n → ℤ) : Prop :=
  (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧ #{i | v i ≠ 0} = k

/-- `J n k D` is the largest size of a family of signed `k`-sets in which no two members have the
scalar product `-D`. -/
noncomputable def J (n k D : ℕ) : ℕ :=
  sSup {m | ∃ F : Finset (Fin n → ℤ), #F = m ∧ (∀ v ∈ F, IsSigned k v) ∧
    ∀ v ∈ F, ∀ w ∈ F, v ≠ w → v ⬝ᵥ w ≠ -D}

/-- `K n k D` is the largest size of a family of signed `k`-sets in which no two members have a
scalar product `≤ -D`. -/
noncomputable def K (n k D : ℕ) : ℕ :=
  sSup {m | ∃ F : Finset (Fin n → ℤ), #F = m ∧ (∀ v ∈ F, IsSigned k v) ∧
    ∀ v ∈ F, ∀ w ∈ F, v ≠ w → ¬ v ⬝ᵥ w ≤ -D}

/-- `g n p q` is the largest size of a family of vectors with `p` entries `1`, `q` entries `-1` and
all other entries `0`, in which no two members have the scalar product `-2q`. -/
noncomputable def g (n p q : ℕ) : ℕ :=
  sSup {m | ∃ F : Finset (Fin n → ℤ), #F = m ∧
    (∀ v ∈ F, (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧ #{i | v i = 1} = p ∧ #{i | v i = -1} = q) ∧
    ∀ v ∈ F, ∀ w ∈ F, v ≠ w → v ⬝ᵥ w ≠ -(2 * q)}

end SignedSets
