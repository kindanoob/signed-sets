import SignedSets.Shadow

/-!
# The count on a regular system of supports

Section 5 of `PROOF.md` (Lemma 10).
-/
open Finset
namespace SignedSets
variable {α : Type*} [DecidableEq α]

/-- What the proof needs from the code: supports with `k` elements, two of them have at most `D`
common elements, and every `D`-element subset of a support lies in at least `4 ^ k + 1` of them. -/
structure System (k D : ℕ) (𝒞 : Finset (Finset α)) : Prop where
  card : ∀ T ∈ 𝒞, #T = k
  inter : ∀ T ∈ 𝒞, ∀ T' ∈ 𝒞, T ≠ T' → #(T ∩ T') ≤ D
  many : ∀ T ∈ 𝒞, ∀ S ⊆ T, #S = D → 4 ^ k + 1 ≤ #(𝒞.filter (S ⊆ ·))

/-- What the proof needs from the families `G T` after the pushes, for the supports in `𝒞`. -/
structure Pushed (D : ℕ) (𝒞 : Finset (Finset α)) (G : Finset α → Finset (Finset α)) : Prop where
  sub : ∀ T, ∀ X ∈ G T, X ⊆ T
  down : ∀ T, ∀ X ∈ G T, ∀ Y, Y ⊆ X → Y ∈ G T
  /-- property (4) -/
  noSplit : ∀ T ∈ 𝒞, ∀ T' ∈ 𝒞, #(T ∩ T') = D → ∀ X ∈ G T, X ⊆ T ∩ T' → (T ∩ T') \ X ∉ G T'

/-- The `j`-element subsets of `T` that are not in `G T`. -/
def miss (G : Finset α → Finset (Finset α)) (j : ℕ) (T : Finset α) : Finset (Finset α) :=
  (T.powersetCard j).filter (· ∉ G T)

/-- The pair `(T, X)` is lonely: for some `D`-element set `S` between `X` and `T`, no other support
that contains `S` has `X`. -/
def Lonely (D : ℕ) (𝒞 : Finset (Finset α)) (G : Finset α → Finset (Finset α))
    (T X S : Finset α) : Prop :=
  X ⊆ S ∧ S ⊆ T ∧ #S = D ∧ ∀ T' ∈ 𝒞, S ⊆ T' → T' ≠ T → X ∉ G T'

variable {k D : ℕ} {𝒞 : Finset (Finset α)} {G : Finset α → Finset (Finset α)}

theorem System.inter_eq (h𝒞 : System k D 𝒞) {T T' S : Finset α} (hT : T ∈ 𝒞) (hT' : T' ∈ 𝒞)
    (hne : T ≠ T') (hS : S ⊆ T) (hS' : S ⊆ T') (hc : #S = D) : T ∩ T' = S :=
  (eq_of_subset_of_card_le (subset_inter hS hS') (by rw [hc]; exact h𝒞.inter T hT T' hT' hne)).symm

/-- (8) -/
theorem sdiff_notMem (h𝒞 : System k D 𝒞) (hG : Pushed D 𝒞 G) {T T' S X : Finset α} (hT : T ∈ 𝒞)
    (hT' : T' ∈ 𝒞) (hne : T ≠ T') (hS : S ⊆ T) (hS' : S ⊆ T') (hc : #S = D) (hX : X ∈ G T)
    (hXS : X ⊆ S) : S \ X ∉ G T' := by
  have h := h𝒞.inter_eq hT hT' hne hS hS' hc
  have := hG.noSplit T hT T' hT' (by rw [h, hc]) X hX (by rwa [h])
  rwa [h] at this

open Classical in
/-- The lonely sets with `a` elements in `G T`. -/
noncomputable def lonely (D : ℕ) (𝒞 : Finset (Finset α)) (G : Finset α → Finset (Finset α))
    (a : ℕ) (T : Finset α) : Finset (Finset α) :=
  (G T).filter fun X => #X = a ∧ ∃ S, Lonely D 𝒞 G T X S

open Classical in
/-- The other sets with `a` elements in `G T`. -/
noncomputable def notLonely (D : ℕ) (𝒞 : Finset (Finset α)) (G : Finset α → Finset (Finset α))
    (a : ℕ) (T : Finset α) : Finset (Finset α) :=
  (G T).filter fun X => #X = a ∧ ¬ ∃ S, Lonely D 𝒞 G T X S

/-- (9) -/
theorem lonely_count (h𝒞 : System k D 𝒞) (hG : Pushed D 𝒞 G) (a : ℕ) :
    2 ^ k * ∑ T ∈ 𝒞, #(lonely D 𝒞 G a T) ≤ ∑ T ∈ 𝒞, #(miss G (D - a) T) := by
  classical
  have hch : ∀ p : Finset α × Finset α, ∃ S, (∃ S, Lonely D 𝒞 G p.1 p.2 S) →
      Lonely D 𝒞 G p.1 p.2 S := by
    intro p
    by_cases h : ∃ S, Lonely D 𝒞 G p.1 p.2 S
    · obtain ⟨S, hS⟩ := h; exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose S hS using hch
  set A : Finset (Finset α × Finset α) :=
    𝒞.biUnion fun T => (lonely D 𝒞 G a T).image fun X => (T, X) with hA
  have hAmem : ∀ p, p ∈ A ↔ p.1 ∈ 𝒞 ∧ p.2 ∈ lonely D 𝒞 G a p.1 := by
    rintro ⟨T, X⟩
    simp only [hA, mem_biUnion, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨T', h1, X', h2, rfl, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨T, h1, X, h2, rfl, rfl⟩
  have hAcard : #A = ∑ T ∈ 𝒞, #(lonely D 𝒞 G a T) := by
    rw [hA, card_biUnion]
    · apply sum_congr rfl
      intro T _
      exact card_image_of_injective _ fun X Y h => (Prod.mk.inj h).2
    · intro T _ T' _ hne
      rw [Function.onFun, disjoint_left]
      rintro p hp hp'
      obtain ⟨X, _, rfl⟩ := mem_image.1 hp
      obtain ⟨X', _, h⟩ := mem_image.1 hp'
      exact hne (Prod.mk.inj h).1.symm
  -- each lonely pair has at least `4 ^ k` other supports
  have hbig : #A * 4 ^ k ≤ #(A.sigma fun p => (𝒞.filter (S p ⊆ ·)).erase p.1) := by
    rw [card_sigma, ← smul_eq_mul]
    apply card_nsmul_le_sum
    intro p hp
    obtain ⟨h1, h2⟩ := (hAmem p).1 hp
    have hL := hS p (mem_filter.1 h2).2.2
    have hm : 4 ^ k + 1 ≤ #(𝒞.filter (S p ⊆ ·)) := h𝒞.many p.1 h1 (S p) hL.2.1 hL.2.2.1
    have hin : p.1 ∈ 𝒞.filter (S p ⊆ ·) := mem_filter.2 ⟨h1, hL.2.1⟩
    rw [card_erase_of_mem hin]
    omega
  have hsmall : #(A.sigma fun p => (𝒞.filter (S p ⊆ ·)).erase p.1)
      ≤ #(𝒞.sigma fun T' => miss G (D - a) T' ×ˢ T'.powerset) := by
    apply card_le_card_of_injOn
      (fun x : (Σ _ : Finset α × Finset α, Finset α) =>
        (⟨x.2, (S x.1 \ x.1.2, x.1.2)⟩ : Σ _ : Finset α, Finset α × Finset α))
    · rintro ⟨p, T'⟩ hx
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_erase, mem_filter] at hx
      obtain ⟨hp, hne, hT', hST'⟩ := hx
      obtain ⟨h1, h2⟩ := (hAmem p).1 hp
      have h3 := mem_filter.1 h2
      have hL := hS p h3.2.2
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, mem_powerset, miss,
        mem_filter, mem_powersetCard]
      refine ⟨hT', ⟨⟨sdiff_subset.trans hST', ?_⟩, ?_⟩, hL.1.trans hST'⟩
      · rw [card_sdiff_of_subset hL.1, hL.2.2.1, h3.2.1]
      · exact sdiff_notMem h𝒞 hG h1 hT' (Ne.symm hne) hL.2.1 hST' hL.2.2.1 h3.1 hL.1
    · rintro ⟨p, T'⟩ hx ⟨p', T''⟩ hx' heq
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_erase, mem_filter] at hx hx'
      obtain ⟨h1, h2⟩ := (hAmem p).1 hx.1
      obtain ⟨h1', h2'⟩ := (hAmem p').1 hx'.1
      have h3 := mem_filter.1 h2
      have h3' := mem_filter.1 h2'
      have hL := hS p h3.2.2
      have hL' := hS p' h3'.2.2
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
      obtain ⟨rfl, hY, hX⟩ := heq
      have hSS : S p = S p' := by
        rw [← sdiff_union_of_subset hL.1, ← sdiff_union_of_subset hL'.1, hY, hX]
      have hTT : p.1 = p'.1 := by
        by_contra hne
        exact hL.2.2.2 p'.1 h1' (hSS ▸ hL'.2.1) (Ne.symm hne) (hX ▸ h3'.1)
      have : p = p' := Prod.ext hTT hX
      subst this; rfl
  have hprod : #(𝒞.sigma fun T' => miss G (D - a) T' ×ˢ T'.powerset)
      = 2 ^ k * ∑ T ∈ 𝒞, #(miss G (D - a) T) := by
    rw [card_sigma, mul_sum]
    apply sum_congr rfl
    intro T hT
    rw [card_product, card_powerset, h𝒞.card T hT, mul_comm]
  have h := hbig.trans (hsmall.trans hprod.le)
  rw [hAcard] at h
  have h4 : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 ^ k by positivity)
  calc _ = (∑ T ∈ 𝒞, #(lonely D 𝒞 G a T)) * 4 ^ k := by rw [h4]; ring
    _ ≤ _ := h

/-- (10) -/
theorem notLonely_disjoint (h𝒞 : System k D 𝒞) (hG : Pushed D 𝒞 G) {a : ℕ}
    {T X Y : Finset α} (hT : T ∈ 𝒞) (hX : X ∈ notLonely D 𝒞 G a T) (hY : Y ⊆ T)
    (hXY : Disjoint X Y) (hc : a + #Y = D) : Y ∉ G T := by
  classical
  obtain ⟨hXG, hXa, hn⟩ := mem_filter.1 hX
  have hXT := hG.sub T X hXG
  have hcard : #(X ∪ Y) = D := by rw [card_union_of_disjoint hXY, hXa, hc]
  have : ∃ T' ∈ 𝒞, X ∪ Y ⊆ T' ∧ T' ≠ T ∧ X ∈ G T' := by
    by_contra hcon
    push Not at hcon
    exact hn ⟨X ∪ Y, subset_union_left, union_subset hXT hY, hcard, hcon⟩
  obtain ⟨T', hT', h1, h2, h3⟩ := this
  have := sdiff_notMem h𝒞 hG hT' hT h2 h1 (union_subset hXT hY) hcard h3 subset_union_left
  rwa [union_sdiff_cancel_left hXY] at this

theorem notLonely_full (h𝒞 : System k D 𝒞) (hG : Pushed D 𝒞 G) {T : Finset α} (hT : T ∈ 𝒞) :
    notLonely D 𝒞 G D T = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  intro X hX
  exact notLonely_disjoint h𝒞 hG hT hX (empty_subset _) (disjoint_empty_right _) (by simp)
    (hG.down T X (mem_filter.1 hX).1 ∅ (empty_subset _))

/-- (11), from the special case of Katona's theorem -/
theorem notLonely_count (h𝒞 : System k D 𝒞) (hG : Pushed D 𝒞 G) (hDk : D < k) {a : ℕ}
    (ha : a < D) {T : Finset α} (hT : T ∈ 𝒞) :
    (k - a) * #(notLonely D 𝒞 G a T) ≤ (D - a) * #(miss G (D - a) T) := by
  classical
  set H := notLonely D 𝒞 G a T with hH
  have hmem : ∀ X ∈ H, X ∈ G T ∧ X ⊆ T ∧ #X = a := fun X hX =>
    ⟨(mem_filter.1 hX).1, hG.sub T X (mem_filter.1 hX).1, (mem_filter.1 hX).2.1⟩
  have hunion : ∀ X ∈ H, ∀ X' ∈ H, #(X ∪ X') < D := by
    intro X hX X' hX'
    by_contra hcon
    push Not at hcon
    obtain ⟨S, h1, h2, h3⟩ := exists_subsuperset_card_eq (subset_union_left (s₁ := X) (s₂ := X'))
      (by rw [(hmem X hX).2.2]; exact ha.le) hcon
    have h4 : S \ X ⊆ X' := by
      intro x hx
      rw [mem_sdiff] at hx
      exact (mem_union.1 (h2 hx.1)).resolve_left hx.2
    refine notLonely_disjoint h𝒞 hG hT hX (h4.trans (hmem X' hX').2.1) disjoint_sdiff ?_
      (hG.down T X' (hmem X' hX').1 _ h4)
    rw [card_sdiff_of_subset h1, h3, (hmem X hX).2.2]; omega
  have hinj : #(H.image (T \ ·)) = #H := by
    apply card_image_of_injOn
    intro X hX X' hX' h
    simp only at h
    rw [← Finset.sdiff_sdiff_eq_self (hmem X hX).2.1, ← Finset.sdiff_sdiff_eq_self (hmem X' hX').2.1, h]
  have hK := card_mul_le_card_shade (𝒜 := H.image (T \ ·)) (r := k - a) (s := D - a - 1)
    (by omega) (by
      intro A hA
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hA
      rw [card_sdiff_of_subset (hmem X hX).2.1, h𝒞.card T hT, (hmem X hX).2.2]) (by
      intro A hA B hB
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hA
      obtain ⟨X', hX', rfl⟩ := mem_image.1 hB
      have h1 : (T \ X) \ (T \ X') ⊆ (X ∪ X') \ X := by
        intro x hx
        simp only [mem_sdiff, mem_union, not_and, not_not] at hx ⊢
        exact ⟨Or.inr (hx.2 hx.1.1), hx.1.2⟩
      have h2 := card_le_card h1
      rw [card_sdiff_of_subset subset_union_left, (hmem X hX).2.2] at h2
      have := hunion X hX X' hX'
      omega)
  rw [hinj, show D - a - 1 + 1 = D - a by omega] at hK
  refine hK.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro Y hY
  obtain ⟨A, hA, hYA, hc⟩ := mem_shade.1 hY
  obtain ⟨X, hX, rfl⟩ := mem_image.1 hA
  have hYT : Y ⊆ T := hYA.trans sdiff_subset
  refine mem_filter.2 ⟨mem_powersetCard.2 ⟨hYT, hc⟩, ?_⟩
  exact notLonely_disjoint h𝒞 hG hT hX hYT
    (disjoint_of_subset_right hYA disjoint_sdiff) (by omega)

omit [DecidableEq α] in
theorem lonely_add_notLonely (a : ℕ) (T : Finset α) :
    #((G T).filter (#· = a)) = #(lonely D 𝒞 G a T) + #(notLonely D 𝒞 G a T) := by
  classical
  unfold lonely notLonely
  rw [← filter_filter, ← filter_filter, card_filter_add_card_filter_not]

/-- For `a < D`, the sets with `a` elements are paid for by the missing sets with `D - a`. -/
theorem level_count (h𝒞 : System k D 𝒞) (hG : Pushed D 𝒞 G) (hDk : D < k) {a : ℕ} (ha : a < D) :
    ∑ T ∈ 𝒞, #((G T).filter (#· = a)) ≤ ∑ T ∈ 𝒞, #(miss G (D - a) T) := by
  have h1 := lonely_count h𝒞 hG a
  have h2 : (k - a) * ∑ T ∈ 𝒞, #(notLonely D 𝒞 G a T)
      ≤ (D - a) * ∑ T ∈ 𝒞, #(miss G (D - a) T) := by
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun T hT => notLonely_count h𝒞 hG hDk ha hT
  simp only [lonely_add_notLonely (D := D) (𝒞 := 𝒞), sum_add_distrib]
  set L := ∑ T ∈ 𝒞, #(lonely D 𝒞 G a T)
  set H := ∑ T ∈ 𝒞, #(notLonely D 𝒞 G a T)
  set M := ∑ T ∈ 𝒞, #(miss G (D - a) T)
  have h3 : k - a ≤ 2 ^ k := (Nat.sub_le _ _).trans Nat.lt_two_pow_self.le
  have h4 : (k - a) * L ≤ M := (Nat.mul_le_mul_right _ h3).trans h1
  have h5 : (D - a + 1) * M ≤ (k - a) * M := Nat.mul_le_mul_right _ (by omega)
  have h6 : 0 < k - a := by omega
  refine Nat.le_of_mul_le_mul_left (?_ : (k - a) * (L + H) ≤ (k - a) * M) h6
  rw [add_mul, one_mul] at h5
  rw [mul_add]
  omega

/-- All sets with `D` or more elements are paid for by the supports without the empty set. -/
theorem big_count (h𝒞 : System k D 𝒞) (hG : Pushed D 𝒞 G) :
    ∑ T ∈ 𝒞, #((G T).filter (D ≤ #·)) ≤ ∑ T ∈ 𝒞, #(miss G 0 T) := by
  have h1 := lonely_count h𝒞 hG D
  rw [Nat.sub_self] at h1
  refine le_trans ?_ h1
  rw [mul_sum]
  apply sum_le_sum
  intro T hT
  rcases ((G T).filter (D ≤ #·)).eq_empty_or_nonempty with h | ⟨X, hX⟩
  · rw [h]; simp
  · rw [mem_filter] at hX
    obtain ⟨X', h2, h3⟩ := exists_subset_card_eq hX.2
    have h4 : 0 < #(lonely D 𝒞 G D T) := by
      have h5 := lonely_add_notLonely (D := D) (𝒞 := 𝒞) (G := G) D T
      rw [notLonely_full h𝒞 hG hT, card_empty, add_zero] at h5
      rw [← h5, card_pos]
      exact ⟨X', mem_filter.2 ⟨hG.down T X hX.1 X' h2, h3⟩⟩
    calc #((G T).filter (D ≤ #·)) ≤ #T.powerset :=
          card_le_card fun Z hZ => mem_powerset.2 (hG.sub T Z (mem_filter.1 hZ).1)
      _ = 2 ^ k := by rw [card_powerset, h𝒞.card T hT]
      _ ≤ _ := Nat.le_mul_of_pos_right _ h4

/-- The sets in `G T` with more than `D / 2` elements. -/
def gain (D : ℕ) (G : Finset α → Finset (Finset α)) (T : Finset α) : Finset (Finset α) :=
  (G T).filter (D < 2 * #·)

/-- The subsets of `T` with fewer than `D / 2` elements that are not in `G T`. -/
def missAll (D : ℕ) (G : Finset α → Finset (Finset α)) (T : Finset α) : Finset (Finset α) :=
  T.powerset.filter fun Y => 2 * #Y < D ∧ Y ∉ G T

/-- Lemma 10 -/
theorem gain_le_missAll (h𝒞 : System k D 𝒞) (hG : Pushed D 𝒞 G) (hD : 0 < D) (hDk : D < k) :
    ∑ T ∈ 𝒞, #(gain D G T) ≤ ∑ T ∈ 𝒞, #(missAll D G T) := by
  classical
  set A := (range D).filter (D < 2 * ·) with hA
  set J := (range D).filter (2 * · < D) with hJ
  have h1 : ∀ T, #(gain D G T) ≤
      ∑ a ∈ A, #((G T).filter (#· = a)) + #((G T).filter (D ≤ #·)) := by
    intro T
    have hsub : gain D G T ⊆
        (A.biUnion fun a => (G T).filter (#· = a)) ∪ (G T).filter (D ≤ #·) := by
      intro X hX
      obtain ⟨h1, h2⟩ := mem_filter.1 hX
      rw [mem_union]
      by_cases h : D ≤ #X
      · exact Or.inr (mem_filter.2 ⟨h1, h⟩)
      · exact Or.inl (mem_biUnion.2 ⟨#X, mem_filter.2 ⟨mem_range.2 (by omega), h2⟩,
          mem_filter.2 ⟨h1, rfl⟩⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right card_biUnion_le _))
  have h2 : ∀ T, #(missAll D G T) = ∑ j ∈ J, #(miss G j T) := by
    intro T
    rw [← card_biUnion]
    · congr 1
      ext Y
      simp only [missAll, miss, hJ, mem_filter, mem_powerset, mem_biUnion, mem_range,
        mem_powersetCard]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨#Y, ⟨by omega, h2⟩, ⟨h1, rfl⟩, h3⟩
      · rintro ⟨j, ⟨_, h2⟩, ⟨h1, rfl⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · intro i _ j _ hij
      rw [Function.onFun, disjoint_left]
      intro Y hY hY'
      simp only [miss, mem_filter, mem_powersetCard] at hY hY'
      exact hij (hY.1.2.symm.trans hY'.1.2)
  have h3 : ∑ a ∈ A, ∑ T ∈ 𝒞, #(miss G (D - a) T) + ∑ T ∈ 𝒞, #(miss G 0 T)
      ≤ ∑ j ∈ J, ∑ T ∈ 𝒞, #(miss G j T) := by
    have hinj : Set.InjOn (D - ·) (A : Set ℕ) := by
      intro a ha b hb hab
      simp only [hA, coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb hab
      omega
    have h0 : 0 ∉ A.image (D - ·) := by
      simp only [hA, mem_image, mem_filter, mem_range]
      rintro ⟨a, ha, h⟩; omega
    rw [← sum_image (f := fun j => ∑ T ∈ 𝒞, #(miss G j T)) hinj, add_comm,
      ← sum_insert (f := fun j => ∑ T ∈ 𝒞, #(miss G j T)) h0]
    apply sum_le_sum_of_subset
    intro j hj
    simp only [hA, hJ, mem_insert, mem_image, mem_filter, mem_range] at hj ⊢
    rcases hj with rfl | ⟨a, ha, rfl⟩ <;> omega
  calc ∑ T ∈ 𝒞, #(gain D G T)
      ≤ ∑ T ∈ 𝒞, (∑ a ∈ A, #((G T).filter (#· = a)) + #((G T).filter (D ≤ #·))) :=
        sum_le_sum fun T _ => h1 T
    _ = ∑ a ∈ A, ∑ T ∈ 𝒞, #((G T).filter (#· = a)) + ∑ T ∈ 𝒞, #((G T).filter (D ≤ #·)) := by
        rw [sum_add_distrib, sum_comm]
    _ ≤ ∑ a ∈ A, ∑ T ∈ 𝒞, #(miss G (D - a) T) + ∑ T ∈ 𝒞, #(miss G 0 T) := by
        apply add_le_add _ (big_count h𝒞 hG)
        apply sum_le_sum
        intro a ha
        exact level_count h𝒞 hG hDk (mem_range.1 (mem_filter.1 ha).1)
    _ ≤ _ := h3
    _ = _ := by rw [sum_comm]; exact sum_congr rfl fun T _ => (h2 T).symm

end SignedSets
