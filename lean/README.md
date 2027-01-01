# Signed sets, in Lean 4

This folder has proofs, checked by Lean, of Theorems 1, 2 and 4 and Corollary 3 of [PROOF.md](../PROOF.md):

- **Forbidding only the product −D allows as many signed k-sets as forbidding all products −D or less**, for 1 ≤ D ≤ k and n ≥ k · 2^(2k+1), with the values in Theorem 1,
- the exact number for D = 2 and k ≥ 3, with the same condition for n,
- the exact number for triples (k = 3) and the product exactly −2, for every n ≥ 3,
- the theorem of Frankl and Kupavskii on vectors with exactly one minus.

## How to check it

Install Lean (elan), then run in this folder:

```
lake exe cache get
lake build
```

The first command downloads the finished Mathlib. The second one builds the files of this folder. For each theorem it lists the axioms, and they are always the three usual ones: `propext`, `Classical.choice`, `Quot.sound`. So everything is checked by Lean's small kernel. The theorems of Katona and of Frankl and Kupavskii are not in Mathlib and are not assumed: what is needed of them is proved here.

## What to read

To know what is proved, you only need `SignedSets/Statement.lean`, the statements in `SignedSets.lean`, and the statements of `g_small` and `g_succ` in `SignedSets/Exact.lean`.

| Lean | In plain words |
|---|---|
| `IsSigned k v` | all entries of v are −1, 0 or 1, and exactly k of them are not 0 |
| `J n k D` | the most signed k-sets on n positions such that no two have the scalar product −D |
| `K n k D` | the same, but no two have a scalar product −D or less |
| `g n p q` | the most vectors with p entries 1, q entries −1 and zeros elsewhere such that no two have the scalar product −2q |
| `J_eq_K` | J = K for 1 ≤ D ≤ k and n ≥ k · 2^(2k+1) |
| `theorem_even`, `theorem_odd`, `theorem_full` | the values of J and K for even D < k, odd D < k, and D = k (Theorem 1) |
| `g_small`, `g_succ` | the theorem of Frankl and Kupavskii (Theorem 2) |
| `J_two` | the exact number for D = 2 (Corollary 3) |
| `triples` | the exact number J for triples and D = 2 (Theorem 4) |

`n.choose k` is the number of ways to choose k things from n, `#F` is the number of members of F, and `v ⬝ᵥ w` is the scalar product.

## The proof, file by file

| File | What it does | In `PROOF.md` |
|---|---|---|
| `Statement.lean` | the definitions | Section 1 |
| `Shadow.lean` | the lemma on shadows (a case of Katona's theorem) | Section 2 |
| `Push.lean` | minuses become pluses | Section 4 |
| `Vectors.lean` | from vectors to pairs of sets (support, minuses) | |
| `Code.lean` | the regular system of supports, from polynomials | Section 5 |
| `Count.lean` | the count on this system | Section 5 |
| `Main.lean` | puts Theorem 1 together, with the lower bounds | Sections 3 to 5 |
| `Shift.lean`, `Link.lean`, `OneMinus.lean` | vectors with exactly one minus | Section 6 |
| `Exact.lean` | the same result for `g`, and the constant for D = 2 | Section 6 |
| `Triples.lean` | triples | Section 7 |
| `Imports.lean` | the parts of Mathlib that are used | |
