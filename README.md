# Signed sets that avoid one scalar product

[![DOI](https://zenodo.org/badge/github/1520435364.svg)](https://doi.org/10.5281/zenodo.25864848)

Take n positions in a row. A *signed k-set* chooses k of them and puts a plus or a minus on each. The other positions stay 0. To compare two signed k-sets, look at their common positions and compute

> (number of equal signs) − (number of opposite signs).

This is their scalar product. An example with k = 3 and n = 4:

| | position 1 | 2 | 3 | 4 | product with A |
|---|---|---|---|---|---|
| A | + | + | + | 0 | |
| B | − | − | 0 | + | −2: opposite at positions 1 and 2 |
| C | − | + | 0 | + | 0: opposite at 1, equal at 2 |

Choose a number D from 1 to k. How many signed k-sets can you collect if no two of them have the product **exactly −D**? And how many if no two have the product **−D or less**? The second rule forbids at least as much, so the second number cannot be larger. (For D = k the two rules are the same.)

Danila Cherkashin and Sergei Kiselev proved that both numbers are equal if D is odd and n is large. In section 6 of [Independence numbers of Johnson-type graphs](https://arxiv.org/abs/1907.06752) (2019, [published 2023](https://doi.org/10.1007/s00574-023-00350-y)) they ask whether this holds for every D.

The case D = k is easy, and the answer was known: both numbers are 2^(k−1) · C(n,k) for every n. So the open cases were D = 2, 4, 6, … with D < k. Cherkashin [lists these numbers as unknown](https://arxiv.org/abs/2508.19775) (2022, English translation 2025), starting with k = 3 and D = 2.

## Results

**1. Yes, both numbers are equal for every D, if n is large.** The proof needs n ≥ k · 2^(2k+1). New here are the even D < k, for the number with "exactly −D". The number for "−D or less" was known for large n. The condition for n is one explicit condition for all D < k, but for odd D explicit conditions are not new: for D = 1 Cherkashin and Kiselev have a better one, n > k · 2^(k+1).

**2. For D = 2 this gives the exact number.** For every k ≥ 3 and n ≥ k · 2^(2k+1) it is

> 2 · C(n,k) + ((k−1)/k) · C(k²−2k, k−1).

Here C(n,k) is the number of ways to choose k positions from n. The second part does not depend on n. It is 2 for k = 3, 42 for k = 4 and 1092 for k = 5. For "−2 or less" and large n this number was known: it follows from two theorems of Frankl and Kupavskii. New is that it also holds for "exactly −2".

**3. For triples (k = 3) and the product exactly −2, the maximum is known for every n:**

| n | 3 | 4 | 5 | 6 | 7 | 8 | every n ≥ 6 |
|---|---|---|---|---|---|---|---|
| **maximum** | **8** | **12** | **24** | **42** | **72** | **114** | **2·C(n,3) + 2** |

For "−2 or less" the numbers are the same, except for n = 3, where the maximum is 4.

Cherkashin and Kiselev hoped for this formula for large n. They proved that this many are possible, and that more than 2·C(n,3) + (8/3)·C(n,2) are impossible for n ≥ 6.

**Small n can differ.** The condition n ≥ k · 2^(2k+1) is what the proof needs. It is probably much more than necessary, but some condition is needed. For k = 4, D = 2 and n = 5 the maximum for "exactly −2" is 40, while the construction for large n has only C(5,4) + 20 = 25 members. For triples with n = 3, 4 and 5 it is also not the best one.

Searches on 28 December 2026 found no earlier proof of the new parts. A search cannot prove that there is none, so please tell me if you know one.

**All three results are also proved in Lean 4**, a program that checks every step of a proof (folder [lean](lean)): result 1, result 2, and the table in result 3 for "exactly −2". No mathematician has reviewed them yet. What AI did here is described in [How AI was used](#how-ai-was-used).

## How to collect that many triples

**The good way for n ≥ 6.** For every three positions take two signed triples: one with three pluses, and one with a minus only at the last of the three positions. That makes 2·C(n,3). For positions 1, 2, 3 you may add two more: the ones with a single minus at position 1 or at position 2. This is Example 2 of Cherkashin and Kiselev.

**A better way for n = 4 and 5.** Take all signed triples that have a plus at position 1. Any two of them agree at position 1, so their product is never −2. There are 4·C(n−1,2) of them: 12 for n = 4 and 24 for n = 5. The first way gives only 10 and 22. From n = 6 on the first way wins, with 42 against 40.

## The idea of the proof

1. **Turn minuses into pluses.** Go through the positions. At each one, change the minus of every signed set to a plus, unless the changed signed set is already in the collection. The size of the collection stays the same.
2. This can create a forbidden product. Frankl and Kupavskii pointed this out and did not use the step for one forbidden product. But one rule survives: two signed sets that have **exactly D common positions** are never opposite at all of them. This rule alone is enough for the rest. This is the main new idea. With it, the proof of Frankl and Kupavskii for "−D or less" can probably also be adapted, if n is large enough. That is only a sketch so far. The count in the next two steps is a different one, and it gives the explicit condition for n.
3. After step 1 the collection has a simple shape: if you change any minus to a plus, the result is in the collection too. In such a collection, signed sets with many minuses are expensive. Each one forces many others, with few minuses, to be absent. Counting this shows that signed sets with more than D/2 minuses do not pay off if n is large.
4. The count uses a small, very regular system of k-sets from coding theory (a Reed–Solomon code). It is placed among the n positions in a random way, and the count for the code gives the count for all k-sets.

![Turning minuses into pluses at one position](pictures/push.svg)

The details are in [PROOF.md](PROOF.md).

## The written proof and the Lean proof

- **[PROOF.md](PROOF.md)** has the complete proof in words, with pictures. It needs no computer. It also proves two older theorems, as far as they are needed:
  - **Peter Frankl and Andrey Kupavskii** found the exact maximum for signed sets with exactly one minus ([Erdős–Ko–Rado theorem for {0,±1}-vectors](https://arxiv.org/abs/1510.03912), *Journal of Combinatorial Theory, Series A* 155, 2018). Results 2 and 3 need it. The case that result 3 needs, two pluses and one minus, was proved earlier by **Saori Adachi and Hiroshi Nozaki** ([On the largest subsets avoiding the diameter of (0,±1)-vectors](https://arxiv.org/abs/1509.01326), 2015, Theorem 2.5). `PROOF.md` shortens the proof of Frankl and Kupavskii. The constructions, the shifting, the weighted sum and one of the counts are theirs. New, as far as I know, is one estimate, (11) in `PROOF.md`. It treats the whole middle range of n in one way, where the original needs several other theorems.
  - **Gyula Katona**'s theorem of 1964 on the shadows of intersecting families. Result 1 needs a special case of it for D ≥ 3. The proof in `PROOF.md` uses known methods of Frankl and Wilson and of Frankl and Füredi.
- **The Lean files** prove Theorems 1, 2 and 4 and Corollary 3 of `PROOF.md`. They use only the three standard axioms of Lean. The two older theorems are not assumed: what is needed of them is proved in the files, using the library Mathlib.

## Check it yourself

**The proof in Lean.** Install Lean (elan). Then run `lake exe cache get` and `lake build` in the folder `lean`. What to read there is in [lean/README.md](lean/README.md).

**The numbers in Python.** You need Python 3.6 or newer and nothing else. In this folder:

```
python check.py
```

It takes a few seconds and ends with `ALL CHECKS PASSED`. The program

- finds the maximum for triples with n = 3, 4, 5 by a full search, and one value for n = 6 (an earlier version of the proof needed it),
- checks the constructions for small n, and the formula in result 2 against the theorem of Frankl and Kupavskii,
- checks the two halves of the main step (minuses to pluses): the pushed families stay disjoint, for all cases on up to three common positions, and the restriction to the common positions, for all collections on three positions,
- tries the whole step on random collections, and tries the counting on small codes with random collections. These parts are only tests.

The program does not prove result 1. `PROOF.md` and the Lean files do.

## Limits

- Lean checks the proofs, but a person should still check that the definitions in `lean/SignedSets/Statement.lean` say what this page says, and that the results are new.
- For D = 4, 6, 8, … with D < k, result 1 says that the two numbers are equal, and it gives a formula that contains another number, for signed sets with exactly D/2 minuses. By a theorem of Frankl and Kupavskii ([Intersection theorems for (−1,0,1)-vectors](https://arxiv.org/abs/2004.08721), Theorem 3) this other number is known for large n up to a constant that does not depend on n. No general formula for this constant was found.
- I do not know from which n on result 2 is true for k ≥ 4.
- The proof gives the largest number, but not a list of all best collections.

## What was known before

- **Cherkashin and Kiselev** asked the question. They solved the case of odd D and the case of product 0, both for large n, and noted that D = k is easy. In their language the two numbers are the independence numbers of the graphs J±(n,k,−D) and K±(n,k,−D).
- **Frankl and Kupavskii** ([Intersection theorems for {0,±1}-vectors and s-cross-intersecting families](https://arxiv.org/abs/1603.00938), 2017, with a correction in 2019) found the number for "−D or less" and large n, and for D = k and every n. For D = 4, 6, … below k it contains the unknown number mentioned above. For "exactly −D" they had it up to an error of order n^(k−1).
- **Adachi and Nozaki** ([On the largest subsets avoiding the diameter of (0,±1)-vectors](https://arxiv.org/abs/1509.01326), 2015) found the maximum for signed triples with exactly one minus and no product −2, which is C(n,3) + 2 for n ≥ 4, and all largest collections.
- **Cherkashin** ([On the chromatic numbers of Johnson type graphs](https://arxiv.org/abs/2508.19775), 2022 in Russian, English translation 2025) lists the exact numbers for even D as unknown, starting with k = 3 and D = 2.
- **Lobatskii and Shubin** ([On the maximum number of vectors in {0,±1}ⁿ with forbidden inner products](https://arxiv.org/abs/2606.12178), 2026) also say that the exact answer for even D and large n is unknown in general. They solve another problem: k = 4 with the products 1 and 2 forbidden.

## Files

| File | What it is |
|---|---|
| `PROOF.md` | The complete proof in words |
| `pictures/` | The pictures in `PROOF.md` |
| `lean/` | The proofs in Lean 4, with their own README |
| `check.py` | The checks |
| `logs/check.txt` | The output of `check.py` |
| `.gitattributes` | Tells Git not to change the line ends |
| `LICENSE` | MIT licence: anyone may reuse the files if they keep the notice |

## Credits

- **Danila Cherkashin and Sergei Kiselev** asked the questions, found the collection for triples and proved the first limits. They also used Reed–Solomon codes and averaging in this way for odd D.
- **Peter Frankl and Andrey Kupavskii** proved the theorem on signed sets with one minus, and the number for "−D or less". Most of the proof of the first theorem in `PROOF.md` follows theirs.
- **Saori Adachi and Hiroshi Nozaki** proved the case of triples with one minus first.

## How AI was used

This repository was developed under my direction with extensive assistance from two AI systems.

- **Claude (Anthropic)** found and proved the general result, the shorter proof of the theorem on one minus with the estimate (11), and the proof for triples without a computer. It also checked the first proof for triples, searched for earlier results, and wrote the Lean files, `check.py`, the pictures and the texts.
- **OpenAI Codex** found the question about triples in the paper of Cherkashin and Kiselev and gave the first proof in this project of the formula for triples. It then checked the general proof, searched for earlier results, and corrected a definition and several statements. On 28 December 2026 it checked the full proof in an earlier layout and built the Lean files. It found no gap and suggested 16 corrections, mostly of credits and wording.
- **I** chose the topic, asked for a generalization and for the Lean proofs, had the work checked by Codex, and decided what to publish.

I read the statement and the proof, ran the checks and looked through the code. I did not verify every step of the proof myself. I take full responsibility for this repository.

**What is checked by a computer.** In the folder `lean`, `lake build` checks the proofs of Theorems 1, 2 and 4 and Corollary 3 of `PROOF.md`. That covers result 1, result 2, and the table in result 3 for "exactly −2". `check.py` finds the maximum for triples with n = 3, 4 and 5 by a full search. Its other checks are small cases and tests, and they do not prove the general results. Not in Lean are the numbers for triples with "−2 or less" and the maximum 40 for k = 4, D = 2 and n = 5. `PROOF.md` has a short proof by hand for the maximum 40 and for "−2 or less" with n = 3. For n ≥ 4 the numbers for "−2 or less" follow from Theorem 4, because the collections that reach them have no product −3 either. No program can check that the results are new.

**No mathematician has reviewed it yet.**

Author: Evgenii Pavlov
