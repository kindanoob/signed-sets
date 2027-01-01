# Proof

This page has the complete proof in words. It needs no computer. All numbered theorems, and the corollary, are also proved in Lean (folder [lean](lean)).

1. [What is proved](#1-what-is-proved)
2. [A lemma on smaller sets](#2-a-lemma-on-smaller-sets)
3. [Collections that are this large](#3-collections-that-are-this-large)
4. [Turning minuses into pluses](#4-turning-minuses-into-pluses)
5. [A regular system of supports](#5-a-regular-system-of-supports)
6. [Vectors with exactly one minus](#6-vectors-with-exactly-one-minus)
7. [Triples](#7-triples)
8. [Sources](#8-sources)

C(n,k) is the number of ways to choose k things from n. |X| is the number of elements of X, and X∖Y is the set of the elements of X that are not in Y.

## 1. What is proved

Let 1 ≤ D ≤ k ≤ n. A *signed k-set* is a vector with n entries −1, 0 or 1, of which exactly k are not 0. The set of these k positions is its *support*. If two signed k-sets have s common positions in their supports and different signs at r of them, their scalar product is s − 2r.

* **J(n,k,D)** is the largest size of a family in which no two members have the scalar product −D.
* **K(n,k,D)** is the largest size of a family in which no two members have a scalar product ≤ −D.

So K(n,k,D) ≤ J(n,k,D).

* **g(n,p,q)** is the largest size of a family of vectors with p entries 1, q entries −1 and all other entries 0, in which no two members have the scalar product −2q. (Here p, q ≥ 1.)

> **Theorem 1.** Let D < k and n ≥ k·2^(2k+1), or let D = k and n ≥ k. Then J(n,k,D) = K(n,k,D), and both are equal to
> * C(n,k) · (C(k,0) + C(k,1) + … + C(k,(D−1)/2)), if D < k is odd,
> * C(n,k) · (C(k,0) + C(k,1) + … + C(k,d−1)) + g(n,k−d,d), if D = 2d < k,
> * C(n,k) · 2^(k−1), if D = k.

> **Theorem 2** (Frankl and Kupavskii [6, Theorems 2 and 3]). Let p ≥ 2. Then
> * g(n,p,1) = p·C(n−1,p) for 2p ≤ n ≤ p²,
> * g(n+1,p,1) = g(n,p,1) + C(n,p) for n ≥ p².

The case p = 2, which is g(n,2,1) = C(n,3) + 2 for n ≥ 4, was proved earlier by Adachi and Nozaki [1, Theorem 2.5].

> **Corollary 3.** For k ≥ 3 and n ≥ k·2^(2k+1): J(n,k,2) = 2·C(n,k) + ((k−1)/k)·C(k²−2k, k−1).

> **Theorem 4.** J(3,3,2) = 8, J(4,3,2) = 12, J(5,3,2) = 24, and J(n,3,2) = 2·C(n,3) + 2 for every n ≥ 6.

### What was known, and what is new

In [3] the numbers J and K are the independence numbers of the graphs J±(n,k,−D) and K±(n,k,−D). Cherkashin and Kiselev ask in Section 6 of [3] whether they are equal. They proved it for odd D and large n [3, Theorem 8]. The case D = k is easy and was known for every n [3, 5]. The number K for large n is due to Frankl and Kupavskii [5, Theorem 5]. They also found J up to an error of order n^(k−1) [5, Theorem 6]. The exact values of J for even D, starting with k = 3 and D = 2, are listed as unknown in [2], and in 2026 the general problem for even D is still called open in [9].

As far as I know, this is new:

* the upper limit for J in Theorem 1 for even D < k,
* Corollary 3 for J (for K and large n the value was known, from [5, Theorem 5] and Theorem 2),
* the upper limits in Theorem 4 (the family for n ≥ 6 is Example 2 in [3], and Section 6 of [3] proposes its size as the value for large n),
* the estimate (11) in the proof of Theorem 2.

**The main point is Lemma 7.** A weaker form of the rule for J survives when minuses are changed to pluses, and it is enough for the rest.

**The condition for n.** The proof gives one explicit condition, n ≥ k·2^(2k+1), for all D < k. For odd D explicit conditions are not new. For D = 1, Cherkashin and Kiselev have the better condition n > k·2^(k+1) [3, Theorem 7]. For other odd D < k a condition can be read off from inequality (8) in [3], and for K and odd D the condition n > 4^k·k² is printed in [5, proof of Theorem 5]. The condition here comes from simple estimates, and there was no attempt to improve it.

**Some condition is necessary.**

* J(3,3,2) = 8, but K(3,3,2) = K(3,3,3) = 4, because on a single support with three positions a product ≤ −2 is −3.
* For k = 4, D = 2 and n = 5 the family in Section 3 has C(5,4) + g(5,3,1) = 5 + 20 = 25 members. (All 20 vectors with one minus can be taken, because 5 < 2·3.) But J(5,4,2) = 40. Vectors with different supports have three common positions and an odd product. On each of the 5 supports, changing the first three signs splits the 16 sign patterns into 8 forbidden pairs, so at most 8 can be taken. The 8 patterns with an even number of minuses can all be taken.

## 2. A lemma on smaller sets

For a family 𝒜 of sets let ∂ₛ𝒜 be the family of all s-element sets that are contained in a member of 𝒜 (the *shadow* of 𝒜).

> **Lemma 5.** Let r, s ≥ 0 and let 𝒜 be a finite family of r-element sets with |A∖B| ≤ s for all A, B in 𝒜.
> * (a) If s ≤ r, then |∂ₛ𝒜| ≥ |𝒜|.
> * (b) If s < r, then (s+1)·|∂ₛ₊₁𝒜| ≥ r·|𝒜|.

This is a special case of a theorem of Katona [8]. The proof of (a) uses the rank of an inclusion matrix, in the spirit of Frankl and Wilson [7]. That such rank statements give limits for shadows is due to Frankl and Füredi, see [4, Section 2].

*Proof of (a).* For a set I let e(I) be the function on 𝒜 whose value at A is 1 if I ⊆ A, and 0 otherwise. Let W be the space spanned by the functions e(S) with S in ∂ₛ𝒜, with rational coefficients.

* If |I| ≤ s, then e(I) is in W. Indeed, the sum of all e(S) with I ⊆ S and S in ∂ₛ𝒜 is C(r−|I|, s−|I|)·e(I), and this factor is not 0.
* Fix B in 𝒜. As a function of A, the number |A∖B| is r minus the sum of e({x}) over all x in B. The product of e({x}) and e(I) is e(I ∪ {x}). So the function A ↦ (|A∖B| − 1)·(|A∖B| − 2)·…·(|A∖B| − s) is a linear combination of functions e(I) with |I| ≤ s, and is in W.
* This function is not 0 at A = B. It is 0 at all other A in 𝒜, because there 1 ≤ |A∖B| ≤ s.

So W contains all functions on 𝒜, and |𝒜| ≤ dim W ≤ |∂ₛ𝒜|. ∎

*Proof of (b).* For an element x let 𝒜ₓ be the family of the sets A∖{x} for all A in 𝒜 that contain x. By (a), |∂ₛ𝒜ₓ| ≥ |𝒜ₓ|. If S is in ∂ₛ𝒜ₓ, then S ∪ {x} is in ∂ₛ₊₁𝒜, and each set in ∂ₛ₊₁𝒜 arises in this way from at most s+1 elements x. So (s+1)·|∂ₛ₊₁𝒜| is at least the sum of |∂ₛ𝒜ₓ| over all x, and this is at least the sum of |𝒜ₓ|, which is r·|𝒜|. ∎

We mostly use the lemma for complements.

> **Lemma 6.** Let 𝒳 be a family of r-element subsets of an m-element set E, and let 0 ≤ s < m − r. If |P∖Q| ≤ s for all P, Q in 𝒳, then at least ((m−r)/(s+1))·|𝒳| of the (s+1)-element subsets of E are disjoint from a member of 𝒳.

*Proof.* Apply Lemma 5(b) to the complements E∖P. They have m − r elements, and (E∖P)∖(E∖Q) = Q∖P. ∎

## 3. Collections that are this large

**D = k.** Every product is at least −k, so J(n,k,k) = K(n,k,k). The product is −k only for two opposite signed sets on the same support. So a family has no product −k if and only if it contains at most one member of each of the 2^(k−1)·C(n,k) opposite pairs. This proves Theorem 1 for D = k.

**D < k.** Take all signed k-sets with fewer than D/2 minuses. If D = 2d, add a largest family of signed k-sets with exactly d minuses and without the product −2d.

Let two members have s common positions and different signs at r of them. Then r ≤ s, so the product is s − 2r ≥ −r. At each of the r positions one of the two has a minus, so r is at most the number of minuses of both together.

* If one of the two has fewer than D/2 minuses, then r < D.
* If both have exactly d minuses, the product is at least −2d, and it is not −2d by the choice of the family.

So K(n,k,D) is at least the number in Theorem 1.

## 4. Turning minuses into pluses

Let F be a family of signed k-sets without the scalar product −D. For a support T let F(T) be the set of sign patterns that F has on T. We only use this consequence:

**(1)** If |T ∩ T′| = D, then no pattern in F(T) is opposite to a pattern in F(T′) on all of T ∩ T′.

**The push at position i.** In every member of F with a minus at i, change this minus to a plus, unless the changed vector is already in F. The size of F and the supports do not change.

![The push at one position: a pattern with a minus becomes a plus, unless the pattern with the plus is already there](pictures/push.svg)

> **Lemma 7.** The push at i keeps property (1).

*Proof.* Let v and w be members after the push, with supports T and T′ and |T ∩ T′| = D, that are opposite on T ∩ T′. There are members v₀ and w₀ before the push that differ from v and w at most at i.

* If i is not in T ∩ T′, then v₀ and w₀ are opposite on T ∩ T′. This contradicts (1).
* If i is in T ∩ T′, let v be the one with a minus at i. The push did not change v. So both v and the vector v′ with a plus at i instead were members before. If w₀ = w, then v and w₀ contradict (1). Otherwise w₀ has a minus at i, and v′ and w₀ contradict (1). ∎

Repeat the pushes until nothing changes. This ends, because every change lowers the number of minuses. Now write each pattern on T as the set of its minus positions, and let G(T) be the family of these subsets of T. Then:

**(2)** The sum of |G(T)| over all supports T is |F|.

**(3)** If X is in G(T) and Y ⊆ X, then Y is in G(T).

**(4)** If |T ∩ T′| = D and X ⊆ T ∩ T′, then not both X is in G(T) and (T ∩ T′)∖X is in G(T′).

*Why this was not used before.* The push can create a pair with the product −D that has more than D common positions. For example, let k = 3 and D = 1. The vectors (−,−,−) and (+,+,+) have the product −3, and the push at the first position changes it to −1. Frankl and Kupavskii [5, after the proof of Theorem 6] point out that for this reason the push cannot be used directly for one forbidden product. Here it can be used, because (1) is all that we need.

With Lemma 7, the proof of the formula for K in [5, Section 5] can probably also be adapted to give Theorem 1 for all sufficiently large n. This is only a sketch so far. The count below is a different one. It treats odd and even D together and gives the explicit condition for n.

**What has to be shown.** From now on let D < k. For a support T

* let **gain(T)** be the number of X in G(T) with |X| > D/2,
* for j < D/2 let **miss(T,j)** be the number of j-element subsets of T that are not in G(T),
* let **miss(T)** be the sum of miss(T,j) over all j < D/2.

> **Lemma 8.** If the sum of gain(T) over all supports is at most the sum of miss(T), then |F| is at most the number in Theorem 1.

*Proof.* |G(T)| is the sum of C(k,j) over all j < D/2, minus miss(T), plus gain(T), plus e(T), where e(T) is the number of sets in G(T) with exactly D/2 elements. For odd D, e(T) = 0.

Let D = 2d. Take the vectors on T with minuses exactly at X, for all T and all X in G(T) with |X| = d. Suppose that two of them have s common positions and r different signs with s − 2r = −2d. Then r ≤ s and r ≤ 2d give s = 2r − 2d ≤ r, so r = s = 2d. So the two sets of minuses are disjoint, and their union is the intersection of the supports. This contradicts (4). So these vectors have no product −2d, and the sum of e(T) is at most g(n,k−d,d). ∎

## 5. A regular system of supports

Cherkashin and Kiselev used Reed–Solomon codes and averaging in this way for odd D [3, Sections 2.1, 2.4 and 4.2]. The count in Lemma 10 is different.

Let q = 2^(2k+1) and n ≥ kq.

**The code.** Take the field with q elements and k different elements a₁, …, aₖ of it. For every polynomial f of degree at most D take the word (f(a₁), …, f(aₖ)). This is a Reed–Solomon code. Two different words agree at no more than D places. For given values at a set I of D places there are exactly q words with these values: if f₀ is the polynomial of degree below D with these values, the words come from the polynomials f₀(z) + c·P(z), where c is any element of the field and P(z) is the product of z − aᵢ over the places i in I.

**From words to supports.** Map the kq pairs (place, symbol) one-to-one to positions in {1, …, n}. Each word becomes the k-element set of the positions of its pairs. We get a family 𝒞 of supports such that:

**(5)** Two different members of 𝒞 have at most D common positions, and every D-element subset S of a member of 𝒞 is contained in exactly q members of 𝒞.

Any two of these q members have exactly the intersection S. We call them the *class* of S.

![The class of S: several supports that all contain S and have nothing else in common. If X is in G(T), then the rest of S is missing in all other supports of the class](pictures/class.svg)

> **Lemma 9.** If, for every one-to-one map, the sum of gain(T) − miss(T) over 𝒞 is at most 0, then the sum over all supports is at most 0.

*Proof.* Choose the map at random, all with the same probability. Then the support of a fixed word is a random k-element subset of {1, …, n}, and all subsets have the same probability. So the expected value of the sum over 𝒞 is |𝒞| times the average of gain(T) − miss(T) over all supports. ∎

> **Lemma 10.** The sum of gain(T) over 𝒞 is at most the sum of miss(T) over 𝒞.

*Proof.* All supports in this proof are members of 𝒞. Let M(j) be the sum of miss(T,j) over 𝒞. Let X be in G(T) with |X| = a and D/2 < a ≤ D, and let S be a D-element set with X ⊆ S ⊆ T. By (4):

**(6)** S∖X is not in G(T′), for every T′ ≠ T in the class of S.

Call the pair (T,X) *lonely* if there is such an S for which no other T′ in the class of S has X in G(T′).

**Lonely pairs.** Let L(a) be the number of lonely pairs with |X| = a, and choose one such S for each. By (6), a lonely pair gives q − 1 triples (T′, S∖X, X), where S∖X is a (D−a)-element subset of T′ that is not in G(T′), and X ⊆ T′. The triple determines S, and then T, because T is the only support in the class of S with X in G(T). For given T′ there are at most 2^k sets X. So (q−1)·L(a) ≤ 2^k·M(D−a), and because of q − 1 ≥ 4^k

**(7)** 2^k·L(a) ≤ M(D−a).

**Pairs that are not lonely, D/2 < a < D.** Fix T, and let H be the family of all X in G(T) with |X| = a for which (T,X) is not lonely. Let X be in H. For every S as above, some T′ ≠ T in the class of S has X in G(T′), and (6) with T and T′ exchanged says that S∖X is not in G(T). So:

**(8)** No (D−a)-element subset of T that is disjoint from a member X of H is in G(T).

Let X and X′ be in H. Then |X ∪ X′| < D. Otherwise there is an S with X ⊆ S ⊆ X ∪ X′ and |S| = D. Then S∖X ⊆ X′ is in G(T) by (3), which contradicts (8). So |X′∖X| ≤ D − a − 1.

By Lemma 6 with E = T, m = k, r = a and s = D − a − 1, at least ((k−a)/(D−a))·|H| of the (D−a)-element subsets of T are disjoint from a member of H. So (8) gives (k−a)·|H| ≤ (D−a)·miss(T,D−a).

**All pairs with D/2 < a < D.** Let N(a) be the number of all pairs (T,X) with X in G(T) and |X| = a. Because of k − a ≤ 2^k and D − a + 1 ≤ k − a,

(k−a)·N(a) ≤ (k−a)·L(a) + (D−a)·M(D−a) ≤ M(D−a) + (D−a)·M(D−a) ≤ (k−a)·M(D−a).

So N(a) ≤ M(D−a).

**Sets with D or more elements.** A pair with |X| = D is always lonely. Otherwise S = X, some T′ ≠ T in the class of S has X in G(T′), and (6) says that the empty set is not in G(T), which contradicts (3). If G(T) has a member with at least D elements, then by (3) it has one with exactly D elements. So there are at most L(D) such supports T (this is L(a) for a = D). Together they have at most 2^k·L(D) ≤ M(0) members.

**The sum.** The sum of gain(T) is at most M(0) plus the sum of M(D−a) over all a with D/2 < a < D. The numbers D − a are different, larger than 0 and smaller than D/2. So this is at most the sum of M(j) over all j < D/2, which is the sum of miss(T). ∎

**Proof of Theorem 1.** For D < k, Lemmas 10, 9 and 8 give the upper limit for J(n,k,D). It is equal to the lower limit for K(n,k,D) in Section 3, and K ≤ J. ∎

## 6. Vectors with exactly one minus

Now we prove Theorem 2. We write a vector with the minus at i and the pluses at P as the pair (i,P), where |P| = p and i is not in P. The positions are 0, 1, 2, …. The product of (i,P) and (j,Q) is −2 if and only if

i is in Q, j is in P, and P ∩ Q = ∅.

We say that the two vectors are then in *conflict*.

**What comes from Frankl and Kupavskii.** The frame of the proof is theirs: the lower limits, the shifting, the families Aᵢ and Bᵢ with (10), and the inequality u·b₀ ≤ (sum of the b⁰ₗ) below are from [6, Sections 3, 4.1, 6 and Proposition 23]. For n ≥ p² the proof is also theirs, except that Lemma 6 takes the place of their Theorem 9 on cross-intersecting families. The estimate (11) and its proof are new, as far as I know. It treats the whole range 2p ≤ n ≤ p² in one way. In the original, this range needs Katona's circle method for n ≤ 3p − 1, and for larger n a detailed analysis of the Kruskal–Katona theorem and a theorem of Frankl on intersecting families with bounded degree.

### 6.1 Lower limits

All vectors with a plus at position 0 have no conflict. There are p·C(n−1,p) of them. If a family on the positions 0, …, n−1 has no conflict, we can add all vectors (n,P) with P ⊆ {0, …, n−1}. No member has a plus at n, so there is no conflict. This adds C(n,p) vectors.

### 6.2 The case n = 2p

A conflict of (i,P) and (j,Q) means that Q is the complement of P and j is in P. So every vector is in conflict with exactly p others. If a family F has no conflict, the p·|F| conflicts of its members all lead to vectors outside of F, and each of these has only p conflicts. So F has at most half of all vectors. This is half of 2p·C(2p−1,p), which is p·C(2p−1,p).

### 6.3 Shifting

Let i < j. The *shift* exchanges the entries at i and j in every member whose entry at i is smaller than its entry at j, unless the new vector is already in the family.

This creates no product −2 [6]. Let v and w be members before the shift, and write ⟨v,w⟩ for their product. If both or none of them are exchanged, the product does not change. Let only v be exchanged, to v′.

* If w has at i an entry at least as large as at j, then ⟨v′,w⟩ − ⟨v,w⟩ = (vⱼ − vᵢ)·(wᵢ − wⱼ) ≥ 0, and −2 is the smallest possible product.
* Otherwise the exchanged vector w′ was a member too, and ⟨v′,w⟩ = ⟨v,w′⟩.

Repeat this for all i < j until nothing changes. This ends, because the sum of (position times entry) falls with every exchange. So we may assume that the family F is *shifted*: if the entry of a member at i is smaller than its entry at j > i, the exchanged vector is a member too.

### 6.4 One more position

Let F be a shifted family without conflicts on the positions 0, …, n, where n ≥ 2p. The members that are 0 at position n form a family on n positions. Let t be the number of all other members. We show:

**(9)** t ≤ C(n,p) if n ≥ p², and t ≤ p·C(n−1,p−1) if p ≥ 3 and 2p ≤ n ≤ p².

*This proves Theorem 2.* The members that are 0 at position n are at most g(n,p,1), so g(n+1,p,1) ≤ g(n,p,1) + t for a largest F. We start with n = 2p and use the second limit for the steps 2p ≤ n < p², with C(n−1,p) + C(n−1,p−1) = C(n,p), and the first limit for n ≥ p². The lower limits were shown in 6.1. For p = 2 the second limit is not needed, because then 2p = p².

For i < n let

* Aᵢ be the family of all S such that (n, S ∪ {i}) is in F,
* Bᵢ be the family of all S such that (i, S ∪ {n}) is in F,

where S runs over the (p−1)-element subsets of the n − 1 positions {0, …, n−1}∖{i}. Let aᵢ = |Aᵢ| and bᵢ = |Bᵢ|.

![The families A and B: vectors with a minus at the last position n and a plus at i, and vectors with a plus at n and the minus at i. Two such vectors are in conflict if the other pluses have no common position](pictures/last-position.svg)

Every member (n,P) is counted in p of the Aᵢ, and every member with a plus at n in one Bᵢ. So

**(10)** p·t is the sum of aᵢ + p·bᵢ over all i from 0 to n − 1.

Exchanging i and n shows Bᵢ ⊆ Aᵢ. Every S in Aᵢ meets every S′ in Bᵢ, because otherwise (n, S ∪ {i}) and (i, S′ ∪ {n}) would be in conflict. In particular any two members of Bᵢ meet.

**The case n ≥ p².** Any two members of Bᵢ meet. So Lemma 6 with m = n − 1, r = p − 1 and s = p − 2 gives at least ((n−p)/(p−1))·bᵢ ≥ p·bᵢ sets with p − 1 elements that are disjoint from a member of Bᵢ. These are not in Aᵢ. So aᵢ + p·bᵢ ≤ C(n−1,p−1) for every i. By (10), p·t ≤ n·C(n−1,p−1) = p·C(n,p).

**The case p ≥ 3 and 2p ≤ n ≤ p².** Let u = n − p and N = C(n−2,p−2). So p ≤ u ≤ p² − p. For l > 0 let b⁰ₗ be the number of members of Bₗ that do not contain 0. We will show:

**(11)** u·(aₗ + p·bₗ) + p·b⁰ₗ ≤ u·(p+1)·N for l = 1, …, n − 1.

First we finish the proof with it. Let S be in B₀. For each of the n − p = u positions l in {1, …, n−1}∖S, exchanging 0 and l shows that S is in Bₗ, and 0 is not in S. So u·b₀ is at most the sum of b⁰ₗ over all l > 0. The sum of (11) over l gives

u·( (sum of aₗ + p·bₗ over l > 0) + p·b₀ ) ≤ u·(n−1)·(p+1)·N.

With a₀ ≤ C(n−1,p−1) and (n−1)·N = (p−1)·C(n−1,p−1) we get from (10)

p·t ≤ (1 + (p−1)·(p+1))·C(n−1,p−1) = p²·C(n−1,p−1).

**Proof of (11).** Fix l. Let E = {1, …, n−1}∖{l}, so |E| = n − 2.

* Let A⁰ and B⁰ be the families of the members of Aₗ and Bₗ that do not contain 0. They consist of (p−1)-element subsets of E.
* Let A¹ and B¹ be the families of the sets S∖{0} for the members S of Aₗ and Bₗ that contain 0. They consist of (p−2)-element subsets of E.

We write a⁰, b⁰, a¹, b¹ for the sizes. There are N subsets of E with p − 2 elements. We know:

* Members of A¹ meet members of B⁰, and members of B¹ meet members of A⁰.
* If P is in B⁰ and x is in P, then exchanging 0 and x shows that P∖{x} is in B¹. So P∖{x} meets every Q in B⁰ ⊆ A⁰. It follows that **|P ∩ Q| ≥ 2 for all P, Q in B⁰**.

Let x be the number of (p−2)-element subsets of E that are disjoint from a member of B⁰, and y the same number for A⁰. None of the first are in A¹, and none of either are in B¹. So

X := N − a¹ ≥ x and Y := N − b¹ ≥ max(x,y).

*A limit for b⁰.* We have |P∖Q| ≤ p − 3 for P, Q in B⁰. So Lemma 6 with m = n − 2, r = p − 1 and s = p − 3 gives (p−2)·x ≥ (u−1)·b⁰.

*A limit for a⁰.* Every member of A⁰ is disjoint from C(u−1,p−2) of the (p−2)-element subsets of E, and each of these is disjoint from at most C(u,p−1) sets in A⁰. So a⁰·C(u−1,p−2) ≤ y·C(u,p−1), which is (p−1)·a⁰ ≤ u·y.

The inequality (11) is equivalent to

**(12)** u·a⁰ + p·(u+1)·b⁰ ≤ u·X + u·p·Y.

From (p−1)·a⁰ ≤ u·Y and p·(p−1) − u ≥ 0 we get

(p−1)·(u·X + u·p·Y − u·a⁰)  
≥ (p−1)·u·X + u·(p·(p−1) − u)·Y  
≥ u·(p²−1−u)·x  
≥ u·(p²−1−u)·(u−1)·b⁰/(p−2).

So (12) follows from

u·(p²−1−u)·(u−1) ≥ p·(p−1)·(p−2)·(u+1).

This is true, because

(u−1)·(p²−1−u) = (u−p)·(p²−p−u) + (p−1)·(p²−p−1) ≥ (p−1)·(p²−p−1)

and u·(p²−p−1) − p·(p−2)·(u+1) = u·(p−1) − p² + 2p ≥ p > 0. This proves (11), (9) and Theorem 2. ∎

### 6.5 Proof of Corollary 3

By Theorem 1, J(n,k,2) = C(n,k) + g(n,p,1) with p = k − 1 ≥ 2, and n ≥ p². By Theorem 2,

g(n,p,1) = p·C(p²−1,p) + C(p²,p) + C(p²+1,p) + … + C(n−1,p) = p·C(p²−1,p) + C(n,p+1) − C(p²,p+1).

As C(p²,p+1) = (p²/(p+1))·C(p²−1,p), this is C(n,p+1) + (p/(p+1))·C(p²−1,p), and p² − 1 = k² − 2k. ∎

## 7. Triples

Now let k = 3 and D = 2. We prove Theorem 4.

### 7.1 Lower limits

For n = 3 all products are odd, so all 8 vectors can be taken. For n = 4 and 5 take the 4·C(n−1,2) signed triples with a plus at one fixed position. A product −2 needs exactly two common positions with different signs at both, which is impossible here. For n ≥ 6 use the family of Section 3, which works for every n. It has C(n,3) + g(n,2,1) members. Theorem 2 with p = 2, which is due to Adachi and Nozaki [1], gives g(4,2,1) = 6 and

**(13)** g(n,2,1) = C(n,3) + 2 for n ≥ 4.

### 7.2 Upper limits: the count

The case n = 3 is clear. Let n ≥ 4. The pushes of Section 4 work for every n, so it is enough to limit the sum of |G(T)|, where (3) and (4) hold.

* If G(T) has no members, call T *empty*. Let 𝒩 be the family of the other supports, and let E be the number of empty ones.
* Call a pair of positions *used* if it is in some G(T).
* Call T *full* if T itself is in G(T).

By (4) with a pair X and the empty set:

**(14)** If a pair is in G(T), every other support that contains this pair is empty.

So a used pair is in G(T) for only one T. Let S be the number of all (T,X) with X in G(T) and |X| = 1, let H be the number of used pairs and C the number of full supports. Then:

**(15)** The sum of |G(T)| is C(n,3) − E + S + H + C.

As in Lemma 8, S ≤ g(n,2,1). By (14) every used pair is contained in exactly n − 3 empty supports, and an empty support contains three pairs. So (n−3)·H ≤ 3E. All three pairs in a full support are used, so 3C ≤ H. By (14), a full support never has exactly two common positions with another support in 𝒩.

### 7.3 The case n ≥ 7

Here H + C ≤ (4/3)·H ≤ ((n−3)/3)·H ≤ E. By (15) and (13) the sum is at most 2·C(n,3) + 2.

### 7.4 The case n = 6

Again it is enough to show H + C ≤ E. We count the pairs (e,T′) where T′ is an empty support, e is a pair in T′, and e is not used. Let I be their number. Each used pair is in exactly three empty supports, so 3E = 3H + I. We show I ≥ 3C. Then 3E ≥ 3H + 3C.

**Claim.** Let T be full and i in T. Then there is an x outside of T such that {i,x} is not used.

*Proof.* Suppose that for each of the three positions x outside of T there is a support Uₓ with {i,x} in G(Uₓ). Then Uₓ is in 𝒩 and Uₓ ≠ T, so Uₓ ∩ T = {i}, and Uₓ contains two of the three positions outside of T. Choose x. Let z be the position outside of T that is not in Uₓ. So U_z ≠ Uₓ, and Uₓ and U_z have a common position y outside of T. The pair {i,y} is in G(U_y) and is contained in Uₓ and U_z. By (14) this gives Uₓ = U_y = U_z, a contradiction. ∎

For each i in T choose such a position, x(i). For each of the 6 ordered pairs (i,j) of different positions in T, the support T′ = {i, j, x(i)} is empty by (14), because {i,j} is in G(T). So ({i,x(i)}, T′) is one of the I counted pairs. For fixed T the counted pair determines i, the only position of {i,x(i)} in T, and then j. So this gives 6 different ones for each full T, and T ∩ T′ is a pair different from e = {i,x(i)}.

Now fix a counted (e,T′). The pair T ∩ T′ is one of the two other pairs in T′, and by (14) it determines the full support T. So (e,T′) comes from at most two full supports. This gives 6C ≤ 2I. ∎

### 7.5 Two supports with a common pair

Let U and V be in 𝒩 with U ∩ V = {x,y}. Then:

**(16)** |G(U)| ≤ 6, |G(V)| ≤ 6, and |G(U)| + |G(V)| ≤ 10.

*Proof.* By (14), {x,y} is not in G(U), so U is not in G(U) either. This leaves at most 6 sets. If {x} or {y} is not in G(U), then (3) leaves only the 4 subsets of a pair. The same holds for V. By (4), not both {x} is in G(U) and {y} is in G(V). So one of the two families has at most 4 members. ∎

### 7.6 The case n = 4

Any two supports have a common pair.

* If 𝒩 has at most one member, the sum is at most 8.
* If 𝒩 has two members, it is at most 10 by (16).
* If 𝒩 has at least three members, then E ≤ 1 and C = 0, so H ≤ 3E and the sum is at most 4 − E + 6 + 3E ≤ 12.

### 7.7 The case n = 5

If 𝒩 has at most three members, the sum is at most 24. So let 𝒩 have at least four.

*No support is full.* Then every |G(T)| is at most 7.

* If 𝒩 has at least five members, then E ≤ 5, and H ≤ 3E/2, rounded down, which is at most E + 2. With S ≤ 12 the sum is at most 10 − E + 12 + E + 2 = 24.
* If 𝒩 has four members, two of them have a common pair. This is true because among any three triples of five positions two have exactly two common positions: if T has only one common position with U and with W, then both U and W contain the two positions outside of T. So by (16) the sum is at most 10 + 7 + 7 = 24.

*Some support T is full.* Every other support in 𝒩 has only one position in T, so it contains the two positions outside of T. There are only three such supports, and any two of them have a common pair. So 𝒩 has exactly four members, and by (16) the sum is at most 8 + 10 + 6 = 24. ∎

## 8. Sources

[1] S. Adachi, H. Nozaki, *On the largest subsets avoiding the diameter of (0,±1)-vectors*, Ars Mathematica Contemporanea 13, no. 1, 1–13. [arXiv:1509.01326](https://arxiv.org/abs/1509.01326) (2015)

[2] D. Cherkashin, *On the chromatic numbers of Johnson type graphs*, Zapiski Nauchnykh Seminarov POMI 518 (2022), 192–200 (in Russian). English translation: Journal of Mathematical Sciences 297 (2026), 462–467. [arXiv:2508.19775](https://arxiv.org/abs/2508.19775)

[3] D. Cherkashin, S. Kiselev, *Independence numbers of Johnson-type graphs*, Bulletin of the Brazilian Mathematical Society, New Series 54 (2023), article 30. [arXiv:1907.06752](https://arxiv.org/abs/1907.06752)

[4] P. Frankl, *Linear independence, a unifying approach to shadow theorems*, European Journal of Combinatorics 57 (2016), 36–39. [doi:10.1016/j.ejc.2016.04.001](https://doi.org/10.1016/j.ejc.2016.04.001)

[5] P. Frankl, A. Kupavskii, *Intersection theorems for {0,±1}-vectors and s-cross-intersecting families*, Moscow Journal of Combinatorics and Number Theory 7 (2017), 91–109. [arXiv:1603.00938](https://arxiv.org/abs/1603.00938). Correction: the same journal 8 (2019), 389–391. The numbers of theorems here are those of version 4 on arXiv.

[6] P. Frankl, A. Kupavskii, *Erdős–Ko–Rado theorem for {0,±1}-vectors*, Journal of Combinatorial Theory, Series A 155 (2018), 157–179. [arXiv:1510.03912](https://arxiv.org/abs/1510.03912)

[7] P. Frankl, R. M. Wilson, *Intersection theorems with geometric consequences*, Combinatorica 1 (1981), 357–368. [doi:10.1007/BF02579457](https://doi.org/10.1007/BF02579457)

[8] G. Katona, *Intersection theorems for systems of finite sets*, Acta Mathematica Academiae Scientiarum Hungaricae 15 (1964), 329–337.

[9] I. Lobatskii, Y. Shubin, *On the maximum number of vectors in {0,±1}ⁿ with forbidden inner products* (2026). [arXiv:2606.12178](https://arxiv.org/abs/2606.12178)
