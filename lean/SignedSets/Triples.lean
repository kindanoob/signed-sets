import SignedSets.Exact

/-!
# Signed triples without the product `-2`, for every number of positions

No computer search is needed. After the pushes, let `ℰ` be the supports `T` with `G T` empty, and call
a pair of positions used if it is a member of some `G T`.
-/
open Finset Matrix
namespace SignedSets
variable {n : ℕ} {G : Finset (Fin n) → Finset (Finset (Fin n))}

/-- What we know about the families `G T` for triples. -/
structure Tri (G : Finset (Fin n) → Finset (Finset (Fin n))) : Prop where
  sub : ∀ T, ∀ X ∈ G T, X ⊆ T
  good : Good 3 2 G
  down : ∀ T, ∀ X ∈ G T, ∀ Y, Y ⊆ X → Y ∈ G T

/-- All triples. -/
def tri (n : ℕ) : Finset (Finset (Fin n)) := univ.powersetCard 3

theorem mem_tri {T : Finset (Fin n)} : T ∈ tri n ↔ #T = 3 := by simp [tri, mem_powersetCard]

theorem card_tri : #(tri n) = n.choose 3 := by simp [tri]

theorem Tri.empty_mem (h : Tri G) {T : Finset (Fin n)} (hT : G T ≠ ∅) : ∅ ∈ G T := by
  obtain ⟨X, hX⟩ := ne_empty_iff_nonempty.1 hT
  exact h.down T X hX ∅ (empty_subset _)

theorem inter_eq {T T' e : Finset (Fin n)} (hT : #T = 3) (hT' : #T' = 3) (hne : T ≠ T')
    (he : e ⊆ T) (he' : e ⊆ T') (hc : #e = 2) : T ∩ T' = e := by
  symm
  apply eq_of_subset_of_card_le (subset_inter he he')
  rw [hc]
  by_contra hcon
  have h1 : T ∩ T' = T := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact hne (eq_of_subset_of_card_le (inter_eq_left.1 h1) (by omega))

/-- If a pair is a member of `G T`, all other supports that contain it are empty. -/
theorem Tri.kill (h : Tri G) {T T' e : Finset (Fin n)} (hT : #T = 3) (hT' : #T' = 3) (hne : T' ≠ T)
    (he : e ∈ G T) (he' : e ⊆ T') (hc : #e = 2) : G T' = ∅ := by
  by_contra hcon
  have h1 := inter_eq hT hT' hne.symm (h.sub T e he) he' hc
  refine h.good T T' hT hT' (by rw [h1, hc]) e he ∅ (h.empty_mem hcon) fun i hi => ?_
  rw [h1] at hi
  simp [hi]

/-- The members with `j` elements. -/
def lev (G : Finset (Fin n) → Finset (Finset (Fin n))) (j : ℕ) (T : Finset (Fin n)) :
    Finset (Finset (Fin n)) := (G T).filter (#· = j)

theorem Tri.card_split (h : Tri G) {T : Finset (Fin n)} (hT : #T = 3) :
    #(G T) = #(lev G 0 T) + #(lev G 1 T) + #(lev G 2 T) + #(lev G 3 T) := by
  rw [card_eq_sum_card_fiberwise (f := card) (t := range 4)]
  · rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]; rfl
  · intro X hX
    have := card_le_card (h.sub T X hX)
    exact mem_coe.2 (mem_range.2 (by omega))

theorem lev_le (h : Tri G) {T : Finset (Fin n)} (hT : #T = 3) (j : ℕ) :
    #(lev G j T) ≤ (3).choose j := by
  rw [← hT, ← card_powersetCard]
  apply card_le_card
  intro X hX
  obtain ⟨a, b⟩ := mem_filter.1 hX
  exact mem_powersetCard.2 ⟨h.sub T X a, b⟩

theorem Tri.card_le (h : Tri G) {T : Finset (Fin n)} (hT : #T = 3) : #(G T) ≤ 8 := by
  have : #(G T) ≤ #T.powerset := card_le_card fun X hX => mem_powerset.2 (h.sub T X hX)
  rwa [card_powerset, hT] at this

/-- `ℰ`: the supports without any member. -/
def emp (G : Finset (Fin n) → Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (tri n).filter (G · = ∅)

/-- The supports with a member. -/
def non (G : Finset (Fin n) → Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (tri n).filter (G · ≠ ∅)

theorem mem_non {T : Finset (Fin n)} : T ∈ non G ↔ #T = 3 ∧ G T ≠ ∅ := by
  rw [non, mem_filter, mem_tri]

theorem mem_emp {T : Finset (Fin n)} : T ∈ emp G ↔ #T = 3 ∧ G T = ∅ := by
  rw [emp, mem_filter, mem_tri]

theorem emp_add_non : #(emp G) + #(non G) = n.choose 3 := by
  rw [← card_tri]; exact card_filter_add_card_filter_not _

theorem sum_lev_zero (h : Tri G) : ∑ T ∈ tri n, #(lev G 0 T) = #(non G) := by
  rw [non, card_filter]
  apply sum_congr rfl
  intro T _
  by_cases hT : G T = ∅
  · simp [hT, lev]
  · have : lev G 0 T = {∅} := by
      ext X
      simp only [lev, mem_filter, card_eq_zero, mem_singleton]
      exact ⟨fun h => h.2, fun hX => ⟨hX ▸ h.empty_mem hT, hX⟩⟩
    simp [hT, this]

theorem sum_non (G : Finset (Fin n) → Finset (Finset (Fin n))) :
    ∑ T ∈ tri n, #(G T) = ∑ T ∈ non G, #(G T) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro T hT hn
  by_contra hc
  exact hn (mem_filter.2 ⟨hT, fun h => hc (by rw [h, card_empty])⟩)

/-- The used pairs. -/
def used (G : Finset (Fin n) → Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (tri n).biUnion (lev G 2)

theorem mem_used {e : Finset (Fin n)} : e ∈ used G ↔ ∃ T, #T = 3 ∧ e ∈ G T ∧ #e = 2 := by
  simp only [used, mem_biUnion, mem_tri, lev, mem_filter]

theorem card_used (h : Tri G) : #(used G) = ∑ T ∈ tri n, #(lev G 2 T) := by
  apply card_biUnion
  intro T hT T' hT' hne
  rw [Function.onFun, disjoint_left]
  intro e he he'
  obtain ⟨a, b⟩ := mem_filter.1 he
  obtain ⟨a', _⟩ := mem_filter.1 he'
  have := h.kill (mem_tri.1 hT) (mem_tri.1 hT') (Ne.symm hne) a (h.sub T' e a') b
  rw [this] at a'
  exact notMem_empty _ a'

/-- The full supports. -/
def full (G : Finset (Fin n) → Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (tri n).filter fun T => T ∈ G T

theorem mem_full {T : Finset (Fin n)} : T ∈ full G ↔ #T = 3 ∧ T ∈ G T := by
  rw [full, mem_filter, mem_tri]

theorem card_full (h : Tri G) : #(full G) = ∑ T ∈ tri n, #(lev G 3 T) := by
  rw [full, card_filter]
  apply sum_congr rfl
  intro T hT
  have hT := mem_tri.1 hT
  have hX : ∀ X ∈ lev G 3 T, X = T := fun X hX =>
    eq_of_subset_of_card_le (h.sub T X (mem_filter.1 hX).1) (by rw [(mem_filter.1 hX).2, hT])
  by_cases hTT : T ∈ G T
  · have : lev G 3 T = {T} := by
      ext X
      rw [mem_singleton]
      exact ⟨hX X, fun h => by rw [h]; exact mem_filter.2 ⟨hTT, hT⟩⟩
    simp [hTT, this]
  · have : lev G 3 T = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro X hX'
      have := hX X hX'
      subst this
      exact hTT (mem_filter.1 hX').1
    simp [hTT, this]

/-- The sum in terms of the four numbers. -/
theorem total (h : Tri G) : ∑ T ∈ tri n, #(G T) =
    #(non G) + ∑ T ∈ tri n, #(lev G 1 T) + #(used G) + #(full G) := by
  rw [← sum_lev_zero h, card_used h, card_full h, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun T hT => h.card_split (mem_tri.1 hT)

theorem singles_le (h : Tri G) : ∑ T ∈ tri n, #(lev G 1 T) ≤ g n 2 1 := by
  have h1 := middle_le_g (n := n) (k := 3) (d := 1) h.sub (by simpa using h.good)
  refine le_trans (le_of_eq ?_) h1
  apply sum_congr rfl
  intro T _
  unfold lev middle
  congr 1
  apply filter_congr
  intro X _; omega

/-- A full support shares no two positions with another support that has a member. -/
theorem full_inter (h : Tri G) {T U : Finset (Fin n)} (hT : T ∈ full G) (hU : U ∈ non G)
    (hne : U ≠ T) : #(T ∩ U) ≠ 2 := by
  intro hc
  obtain ⟨a, b⟩ := mem_full.1 hT
  obtain ⟨c, d⟩ := mem_non.1 hU
  exact d (h.kill a c hne (h.down T T b _ inter_subset_left) inter_subset_right hc)

theorem three_full_le (h : Tri G) : 3 * #(full G) ≤ #(used G) := by
  rw [card_used h, mul_comm, ← smul_eq_mul, ← sum_const]
  refine (sum_le_sum fun T hT => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
  obtain ⟨a, b⟩ := mem_full.1 hT
  have : #(T.powersetCard 2) = 3 := by rw [card_powersetCard, a]; rfl
  rw [← this]
  apply card_le_card
  intro e he
  obtain ⟨c, d⟩ := mem_powersetCard.1 he
  exact mem_filter.2 ⟨h.down T T b e c, d⟩

/-- The number of triples that contain a pair. -/
theorem card_above {e : Finset (Fin n)} (he : #e = 2) : #((tri n).filter (e ⊆ ·)) = n - 2 := by
  have := card_between (I := e) (A := (univ : Finset (Fin n))) (s := 3) (subset_univ _) (by omega)
  rw [he, card_univ, Fintype.card_fin, Nat.choose_one_right] at this
  exact this

theorem card_above_emp (h : Tri G) {e : Finset (Fin n)} (he : e ∈ used G) :
    n - 3 ≤ #((emp G).filter (e ⊆ ·)) := by
  obtain ⟨T, hT, heT, hc⟩ := mem_used.1 he
  have h1 : ((tri n).filter (e ⊆ ·)).erase T ⊆ (emp G).filter (e ⊆ ·) := by
    intro T' hT'
    obtain ⟨a, b⟩ := mem_erase.1 hT'
    obtain ⟨c, d⟩ := mem_filter.1 b
    exact mem_filter.2 ⟨mem_emp.2 ⟨mem_tri.1 c, h.kill hT (mem_tri.1 c) a heT d hc⟩, d⟩
  have h2 := card_le_card h1
  rw [card_erase_of_mem (mem_filter.2 ⟨mem_tri.2 hT, h.sub T e heT⟩), card_above hc] at h2
  omega

/-- Every used pair makes `n - 3` supports empty, and an empty support contains three pairs. -/
theorem used_le (h : Tri G) : (n - 3) * #(used G) ≤ 3 * #(emp G) := by
  rw [mul_comm, mul_comm 3]
  apply card_mul_le_card_mul (fun e T => e ⊆ T)
  · intro e he; exact card_above_emp h he
  · intro T hT
    have : #(T.powersetCard 2) = 3 := by rw [card_powersetCard, (mem_emp.1 hT).1]; rfl
    rw [← this]
    apply card_le_card
    intro e he
    obtain ⟨a, b⟩ := mem_filter.1 he
    obtain ⟨_, _, _, c⟩ := mem_used.1 a
    exact mem_powersetCard.2 ⟨b, c⟩

/-! ### Six positions -/

/-- With six positions, every element `i` of a full support has a position `x` outside of it such that
the pair `{i, x}` is not used. -/
theorem exists_unused {G : Finset (Fin 6) → Finset (Finset (Fin 6))} (h : Tri G)
    {T : Finset (Fin 6)} (hT : T ∈ full G) {i : Fin 6} (hi : i ∈ T) : ∃ x ∉ T, {i, x} ∉ used G := by
  by_contra hcon
  push Not at hcon
  have hT3 := (mem_full.1 hT).1
  have hU : ∀ x ∉ T, ∃ U ∈ non G, {i, x} ∈ G U ∧ i ∈ U ∧ x ∈ U ∧ T ∩ U = {i} := by
    intro x hx
    obtain ⟨U, a, b, _⟩ := mem_used.1 (hcon x hx)
    have hs := h.sub U _ b
    have hiU : i ∈ U := hs (by simp)
    have hxU : x ∈ U := hs (by simp)
    have hUn : U ∈ non G := mem_non.2 ⟨a, fun he => by rw [he] at b; exact notMem_empty _ b⟩
    refine ⟨U, hUn, b, hiU, hxU, ?_⟩
    have hne : U ≠ T := fun h => hx (h ▸ hxU)
    have h2 := full_inter h hT hUn hne
    have h3 : T ∩ U ⊆ U.erase x := fun y hy =>
      mem_erase.2 ⟨fun h => hx (h ▸ (mem_inter.1 hy).1), (mem_inter.1 hy).2⟩
    have h4 := card_le_card h3
    rw [card_erase_of_mem hxU, a] at h4
    symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.2 (mem_inter.2 ⟨hi, hiU⟩)
    · rw [card_singleton]; omega
  have hone : ∀ x U V, #({i, x} : Finset (Fin 6)) = 2 → U ∈ non G → V ∈ non G → {i, x} ∈ G U →
      i ∈ V → x ∈ V → V = U := by
    intro x U V hc hU hV a b c
    by_contra hne
    exact (mem_non.1 hV).2 (h.kill (mem_non.1 hU).1 (mem_non.1 hV).1 hne a
      (insert_subset b (singleton_subset_iff.2 c)) hc)
  have hpair : ∀ x ∉ T, #({i, x} : Finset (Fin 6)) = 2 := fun x hx =>
    card_pair fun h => hx (h ▸ hi)
  have hTc : #Tᶜ = 3 := by rw [card_compl, Fintype.card_fin, hT3]
  -- `U` without `i` has two of the three positions outside of `T`
  have hW : ∀ U ∈ non G, i ∈ U → T ∩ U = {i} → U.erase i ⊆ Tᶜ ∧ #(U.erase i) = 2 := by
    intro U a b c
    refine ⟨fun y hy => ?_, by rw [card_erase_of_mem b, (mem_non.1 a).1]⟩
    obtain ⟨d, e⟩ := mem_erase.1 hy
    rw [mem_compl]
    intro hyT
    have : y ∈ T ∩ U := mem_inter.2 ⟨hyT, e⟩
    rw [c, mem_singleton] at this
    exact d this
  obtain ⟨x, hx⟩ : Tᶜ.Nonempty := by rw [← card_pos]; omega
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := hU x (mem_compl.1 hx)
  obtain ⟨w1, w2⟩ := hW U u1 u3 u5
  obtain ⟨z, hz, hzU⟩ : ∃ z ∈ Tᶜ, z ∉ U.erase i := by
    by_contra hc
    push Not at hc
    have := card_le_card (show Tᶜ ⊆ U.erase i from hc)
    omega
  obtain ⟨V, v1, v2, v3, v4, v5⟩ := hU z (mem_compl.1 hz)
  obtain ⟨w3, w4⟩ := hW V v1 v3 v5
  have hUV : U ≠ V := by
    intro h
    exact hzU (mem_erase.2 ⟨fun h' => (mem_compl.1 hz) (h' ▸ hi), h ▸ v4⟩)
  -- two pairs among three positions have a common one
  obtain ⟨y, hy⟩ : (U.erase i ∩ V.erase i).Nonempty := by
    rw [← card_pos]
    have h1 := card_union_add_card_inter (U.erase i) (V.erase i)
    have h2 := card_le_card (union_subset w1 w3)
    omega
  obtain ⟨y1, y2⟩ := mem_inter.1 hy
  have hyT := mem_compl.1 (w1 y1)
  obtain ⟨W, x1, x2, x3, x4, _⟩ := hU y hyT
  have e1 := hone y W U (hpair y hyT) x1 u1 x2 u3 (mem_erase.1 y1).2
  have e2 := hone y W V (hpair y hyT) x1 v1 x2 v3 (mem_erase.1 y2).2
  exact hUV (e1.trans e2.symm)

/-- Six positions: the empty supports pay for all pairs and all full supports. -/
theorem six {G : Finset (Fin 6) → Finset (Finset (Fin 6))} (h : Tri G) :
    #(used G) + #(full G) ≤ #(emp G) := by
  classical
  -- pairs (e, T') with an unused pair e in an empty support T'
  set Inc : Finset (Finset (Fin 6) × Finset (Fin 6)) :=
    (((univ : Finset (Fin 6)).powersetCard 2 \ used G) ×ˢ emp G).filter (fun p => p.1 ⊆ p.2)
    with hInc
  have h1 : 3 * #(emp G) = ∑ e ∈ (univ : Finset (Fin 6)).powersetCard 2, #((emp G).filter (e ⊆ ·)) := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset (Fin 6)).powersetCard 2) (t := emp G) (fun e T => e ⊆ T)
    unfold bipartiteAbove bipartiteBelow at this
    rw [this, mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro T hT
    have h3 : #(T.powersetCard 2) = 3 := by rw [card_powersetCard, (mem_emp.1 hT).1]; rfl
    rw [← h3]
    congr 1
    ext e
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have husub : used G ⊆ (univ : Finset (Fin 6)).powersetCard 2 := fun e he => by
    obtain ⟨_, _, _, c⟩ := mem_used.1 he
    exact mem_powersetCard.2 ⟨subset_univ _, c⟩
  have h2 : ∑ e ∈ (univ : Finset (Fin 6)).powersetCard 2 \ used G, #((emp G).filter (e ⊆ ·)) = #Inc := by
    rw [hInc, card_filter, sum_product]
    exact sum_congr rfl fun e _ => card_filter _ _
  have h3 : 3 * #(used G) ≤ ∑ e ∈ used G, #((emp G).filter (e ⊆ ·)) := by
    rw [mul_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun e he => card_above_emp h he
  rw [← sum_sdiff husub, h2] at h1
  suffices h4 : #(full G) * 6 ≤ #Inc * 2 by omega
  apply card_mul_le_card_mul fun T p => #(T ∩ p.2) = 2 ∧ T ∩ p.2 ≠ p.1
  · intro T hT
    have hT3 := (mem_full.1 hT).1
    have hTT := (mem_full.1 hT).2
    choose! x hx hxu using fun i (hi : i ∈ T) => exists_unused h hT hi
    have hc : #T.offDiag = 6 := by rw [offDiag_card, hT3]
    refine hc.ge.trans ?_
    apply card_le_card_of_injOn (fun p => ({p.1, x p.1}, {p.1, p.2, x p.1}))
    · rintro ⟨i, j⟩ hp
      obtain ⟨hi, hj, hij⟩ := mem_offDiag.1 (mem_coe.1 hp)
      have hix : i ≠ x i := fun h => hx i hi (h ▸ hi)
      have hjx : j ≠ x i := fun h => hx i hi (h ▸ hj)
      have hint : T ∩ {i, j, x i} = {i, j} := by
        ext y
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨a, b | b | b⟩
          · exact Or.inl b
          · exact Or.inr b
          · exact absurd (b ▸ a) (hx i hi)
        · rintro (rfl | rfl)
          · exact ⟨hi, Or.inl rfl⟩
          · exact ⟨hj, Or.inr (Or.inl rfl)⟩
      have h33 : #({i, j, x i} : Finset (Fin 6)) = 3 := card_eq_three.2 ⟨i, j, x i, hij, hix, hjx, rfl⟩
      have hneT : ({i, j, x i} : Finset (Fin 6)) ≠ T := fun h => hx i hi (h ▸ by simp)
      refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨mem_sdiff.2
        ⟨mem_powersetCard.2 ⟨subset_univ _, card_pair hix⟩, hxu i hi⟩, mem_emp.2 ⟨h33, ?_⟩⟩, ?_⟩, ?_, ?_⟩)
      · refine h.kill hT3 h33 hneT (e := {i, j}) (h.down T T hTT _ ?_) ?_ (card_pair hij)
        · exact insert_subset hi (singleton_subset_iff.2 hj)
        · intro y; simp only [mem_insert, mem_singleton]; tauto
      · intro y; simp only [mem_insert, mem_singleton]; tauto
      · simp only [hint]; exact card_pair hij
      · simp only [hint]
        intro he
        have : j ∈ ({i, x i} : Finset (Fin 6)) := by rw [← he]; simp
        simp only [mem_insert, mem_singleton] at this
        exact this.elim (fun h => hij h.symm) hjx
    · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' he
      obtain ⟨hi, hj, hij⟩ := mem_offDiag.1 (mem_coe.1 hp)
      obtain ⟨hi', hj', hij'⟩ := mem_offDiag.1 (mem_coe.1 hp')
      simp only at hi hj hij hi' hj' hij'
      obtain ⟨e1, e2⟩ := Prod.mk.inj he
      simp only at e1 e2
      have a1 : i = i' := by
        have : i ∈ ({i', x i'} : Finset (Fin 6)) := by rw [← e1]; simp
        simp only [mem_insert, mem_singleton] at this
        exact this.resolve_right fun h => hx i' hi' (h ▸ hi)
      subst a1
      have a2 : j = j' := by
        have : j ∈ ({i, j', x i} : Finset (Fin 6)) := by rw [← e2]; simp
        simp only [mem_insert, mem_singleton] at this
        exact (this.resolve_left (Ne.symm hij)).resolve_right fun h => hx i hi (h ▸ hj)
      rw [a2]
  · rintro ⟨e, T'⟩ hp
    obtain ⟨a, hsub⟩ := mem_filter.1 hp
    obtain ⟨a1, a2⟩ := mem_product.1 a
    have hec := (mem_powersetCard.1 (mem_sdiff.1 a1).1).2
    have hT' := (mem_emp.1 a2).1
    simp only at hsub hec hT'
    have hcard : #((T'.powersetCard 2).erase e) = 2 := by
      rw [card_erase_of_mem (mem_powersetCard.2 ⟨hsub, hec⟩), card_powersetCard, hT']; rfl
    refine le_trans ?_ hcard.le
    apply card_le_card_of_injOn (fun T => T ∩ T')
    · intro T hT
      obtain ⟨_, b, c⟩ := mem_filter.1 (mem_coe.1 hT)
      exact mem_coe.2 (mem_erase.2 ⟨c, mem_powersetCard.2 ⟨inter_subset_right, b⟩⟩)
    · intro T hT V hV heq
      obtain ⟨t1, t2, _⟩ := mem_filter.1 (mem_coe.1 hT)
      obtain ⟨v1, _, _⟩ := mem_filter.1 (mem_coe.1 hV)
      obtain ⟨t3, t4⟩ := mem_full.1 t1
      obtain ⟨v3, v4⟩ := mem_full.1 v1
      simp only at heq t2
      by_contra hne
      have hsV : T ∩ T' ⊆ V := by rw [heq]; exact inter_subset_left
      have := h.kill t3 v3 (Ne.symm hne) (h.down T T t4 _ inter_subset_left) hsV t2
      rw [this] at v4
      exact notMem_empty _ v4

/-! ### Four and five positions -/

/-- Two supports with members and with two common positions have together at most 10 members. -/
theorem two_supports (h : Tri G) {U V : Finset (Fin n)} (hU : U ∈ non G) (hV : V ∈ non G)
    (hne : U ≠ V) (hc : #(U ∩ V) = 2) : #(G U) ≤ 6 ∧ #(G V) ≤ 6 ∧ #(G U) + #(G V) ≤ 10 := by
  obtain ⟨x, y, hxy, hq⟩ := card_eq_two.1 hc
  have aux : ∀ U V : Finset (Fin n), U ∈ non G → V ∈ non G → U ≠ V → U ∩ V = {x, y} →
      #(G U) ≤ 6 ∧ (∀ z, z = x ∨ z = y → {z} ∉ G U → #(G U) ≤ 4) := by
    intro U V hU hV hne hq
    have hU3 := (mem_non.1 hU).1
    have hxyc : #({x, y} : Finset (Fin n)) = 2 := card_pair hxy
    have hqU : {x, y} ⊆ U := hq ▸ inter_subset_left
    have hq1 : {x, y} ∉ G U := fun hin => (mem_non.1 hV).2
      (h.kill hU3 (mem_non.1 hV).1 hne.symm hin (hq ▸ inter_subset_right) hxyc)
    have hq2 : U ∉ G U := fun hin => hq1 (h.down U U hin _ hqU)
    have hUq : U ≠ {x, y} := fun h => by rw [h, hxyc] at hU3; omega
    constructor
    · have h1 : G U ⊆ (U.powerset.erase U).erase {x, y} := fun X hX =>
        mem_erase.2 ⟨fun h => hq1 (h ▸ hX), mem_erase.2 ⟨fun h => hq2 (h ▸ hX),
          mem_powerset.2 (h.sub U X hX)⟩⟩
      have h2 := card_le_card h1
      rw [card_erase_of_mem (mem_erase.2 ⟨hUq.symm, mem_powerset.2 hqU⟩),
        card_erase_of_mem (mem_powerset.2 subset_rfl), card_powerset, hU3] at h2
      omega
    · intro z hz hzn
      have hzU : z ∈ U := by
        rcases hz with rfl | rfl <;> exact hqU (by simp)
      have h1 : G U ⊆ (U.erase z).powerset := fun X hX => mem_powerset.2 fun a ha =>
        mem_erase.2 ⟨fun haz => hzn (h.down U X hX _ (singleton_subset_iff.2 (haz ▸ ha))),
          h.sub U X hX ha⟩
      have h2 := card_le_card h1
      rw [card_powerset, card_erase_of_mem hzU, hU3] at h2
      omega
  have hq' : V ∩ U = {x, y} := by rw [inter_comm, hq]
  obtain ⟨u1, u2⟩ := aux U V hU hV hne hq
  obtain ⟨v1, v2⟩ := aux V U hV hU hne.symm hq'
  refine ⟨u1, v1, ?_⟩
  -- a minus at `x` alone and a minus at `y` alone are opposite
  have : {x} ∉ G U ∨ {y} ∉ G V := by
    by_contra hcon
    push Not at hcon
    refine h.good U V (mem_non.1 hU).1 (mem_non.1 hV).1 hc _ hcon.1 _ hcon.2 fun i hi => ?_
    rw [hq, mem_insert, mem_singleton] at hi
    simp only [mem_singleton]
    rcases hi with rfl | rfl
    · simp [hxy]
    · simp [hxy.symm]
  rcases this with h1 | h1
  · have := u2 x (Or.inl rfl) h1; omega
  · have := v2 y (Or.inr rfl) h1; omega

theorem four {G : Finset (Fin 4) → Finset (Finset (Fin 4))} (h : Tri G) :
    ∑ T ∈ tri 4, #(G T) ≤ 12 := by
  have h1 := emp_add_non (G := G)
  have h2 := used_le h
  have h3 := three_full_le h
  have h4 := total h
  have h5 := (singles_le h).trans (g_small (n := 4) (p := 2) le_rfl le_rfl (by norm_num)).le
  have c1 : Nat.choose 4 3 = 4 := rfl
  have c2 : 2 * Nat.choose (4 - 1) 2 = 6 := rfl
  rw [c1] at h1
  rw [c2] at h5
  have hcap : ∀ U ∈ non G, ∀ V ∈ non G, U ≠ V → #(U ∩ V) = 2 := by
    intro U hU V hV hne
    have a := card_union_add_card_inter U V
    have b : #(U ∪ V) ≤ 4 := by simpa using card_le_univ (U ∪ V)
    rw [(mem_non.1 hU).1, (mem_non.1 hV).1] at a
    have c := card_le_card (inter_subset_left (s₁ := U) (s₂ := V))
    rw [(mem_non.1 hU).1] at c
    by_contra hcon
    have d : U ∩ V = U := eq_of_subset_of_card_le inter_subset_left (by rw [(mem_non.1 hU).1]; omega)
    exact hne (eq_of_subset_of_card_le (inter_eq_left.1 d)
      (by rw [(mem_non.1 hU).1, (mem_non.1 hV).1]))
  by_cases hN : #(non G) ≤ 1
  · rw [sum_non]
    have := sum_le_card_nsmul (non G) (fun T => #(G T)) 8 fun T hT => h.card_le (mem_non.1 hT).1
    rw [smul_eq_mul] at this
    omega
  · have hC : #(full G) = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro T hT
      have hTn : T ∈ non G := mem_non.2 ⟨(mem_full.1 hT).1, fun he => by
        have := (mem_full.1 hT).2
        rw [he] at this
        exact notMem_empty _ this⟩
      obtain ⟨U, hU, hne⟩ := exists_mem_ne (by omega : 1 < #(non G)) T
      exact full_inter h hT hU hne (hcap T hTn U hU hne.symm)
    by_cases hN2 : #(non G) = 2
    · obtain ⟨U, V, hne, hUV⟩ := card_eq_two.1 hN2
      rw [sum_non, hUV, sum_pair hne]
      have hU : U ∈ non G := by rw [hUV]; simp
      have hV : V ∈ non G := by rw [hUV]; simp
      have := two_supports h hU hV hne (hcap U hU V hV hne)
      omega
    · omega

/-- Two triples among five positions that both share at most one position with a third triple. -/
theorem five_two {T U W : Finset (Fin 5)} (hT : #T = 3) (hU : #U = 3) (hW : #W = 3) (hUW : U ≠ W)
    (hUT : U ≠ T) (hWT : W ≠ T) (h1 : #(T ∩ U) ≠ 2) (h2 : #(T ∩ W) ≠ 2) : #(U ∩ W) = 2 := by
  have hTc : #Tᶜ = 2 := by rw [card_compl, Fintype.card_fin, hT]
  have aux : ∀ Z : Finset (Fin 5), #Z = 3 → Z ≠ T → #(T ∩ Z) ≠ 2 → Tᶜ ⊆ Z := by
    intro Z hZ hne h
    have e1 : #(T ∩ Z) ≠ 3 := by
      intro e
      have e6 : T ∩ Z = T := eq_of_subset_of_card_le inter_subset_left (by omega)
      have e7 : T ∩ Z = Z := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hne (e7.symm.trans e6)
    have e2 := card_le_card (inter_subset_left (s₁ := T) (s₂ := Z))
    have e3 := card_sdiff_add_card_inter Z T
    rw [inter_comm] at e3
    have e4 : Z \ T = Tᶜ :=
      eq_of_subset_of_card_le (fun x hx => mem_compl.2 (mem_sdiff.1 hx).2) (by omega)
    rw [← e4]; exact sdiff_subset
  rw [inter_eq hU hW hUW (aux U hU hUT h1) (aux W hW hWT h2) hTc, hTc]

/-- Among three triples of five positions, two have exactly two common positions. -/
theorem five_three {𝒩 : Finset (Finset (Fin 5))} (h3 : ∀ T ∈ 𝒩, #T = 3) (hc : #𝒩 = 3) :
    ∃ U ∈ 𝒩, ∃ V ∈ 𝒩, U ≠ V ∧ #(U ∩ V) = 2 := by
  obtain ⟨T, U, W, a, b, c, rfl⟩ := card_eq_three.1 hc
  by_cases h1 : #(T ∩ U) = 2
  · exact ⟨T, by simp, U, by simp, a, h1⟩
  · by_cases h2 : #(T ∩ W) = 2
    · exact ⟨T, by simp, W, by simp, b, h2⟩
    · exact ⟨U, by simp, W, by simp, c, five_two (h3 T (by simp)) (h3 U (by simp)) (h3 W (by simp))
        c a.symm b.symm h1 h2⟩

theorem five {G : Finset (Fin 5) → Finset (Finset (Fin 5))} (h : Tri G) :
    ∑ T ∈ tri 5, #(G T) ≤ 24 := by
  have h1 := emp_add_non (G := G)
  have h2 := used_le h
  have h3 := three_full_le h
  have h4 := total h
  have h5 := (singles_le h).trans (g_two (n := 5) (by norm_num)).le
  have c1 : Nat.choose 5 3 = 10 := rfl
  rw [c1] at h1 h5
  by_cases hN : #(non G) ≤ 3
  · rw [sum_non]
    have := sum_le_card_nsmul (non G) (fun T => #(G T)) 8 fun T hT => h.card_le (mem_non.1 hT).1
    rw [smul_eq_mul] at this
    omega
  · by_cases hF : full G = ∅
    · rw [hF, card_empty] at h4 h3
      by_cases hN4 : #(non G) = 4
      · -- two of the four supports have two common positions
        obtain ⟨𝒩, h𝒩, hc⟩ := exists_subset_card_eq (s := non G) (n := 3) (by omega)
        obtain ⟨U, hU, V, hV, hne, hUV⟩ := five_three (fun T hT => (mem_non.1 (h𝒩 hT)).1) hc
        have hU := h𝒩 hU
        have hV := h𝒩 hV
        have h6 := two_supports h hU hV hne hUV
        have hV' : V ∈ (non G).erase U := mem_erase.2 ⟨hne.symm, hV⟩
        rw [sum_non, ← add_sum_erase _ _ hU, ← add_sum_erase _ _ hV']
        have h7 := sum_le_card_nsmul (((non G).erase U).erase V) (fun T => #(G T)) 7 (by
          intro T hT
          have hTn := mem_of_mem_erase (mem_of_mem_erase hT)
          have hT3 := (mem_non.1 hTn).1
          have hnot : T ∉ G T := fun hin => by
            have : T ∈ full G := mem_full.2 ⟨hT3, hin⟩
            rw [hF] at this
            exact notMem_empty _ this
          have h8 : G T ⊆ T.powerset.erase T := fun X hX =>
            mem_erase.2 ⟨fun h => hnot (h ▸ hX), mem_powerset.2 (h.sub T X hX)⟩
          have h9 := card_le_card h8
          rw [card_erase_of_mem (mem_powerset.2 subset_rfl), card_powerset, hT3] at h9
          exact h9)
        rw [card_erase_of_mem hV', card_erase_of_mem hU, hN4, smul_eq_mul] at h7
        omega
      · omega
    · obtain ⟨T, hT⟩ := ne_empty_iff_nonempty.1 hF
      have hT3 := (mem_full.1 hT).1
      have hTn : T ∈ non G := mem_non.2 ⟨hT3, fun he => by
        have := (mem_full.1 hT).2
        rw [he] at this
        exact notMem_empty _ this⟩
      have hall : ∀ U ∈ (non G).erase T, ∀ W ∈ (non G).erase T, U ≠ W → #(U ∩ W) = 2 := by
        intro U hU W hW hne
        obtain ⟨a, b⟩ := mem_erase.1 hU
        obtain ⟨c, d⟩ := mem_erase.1 hW
        exact five_two hT3 (mem_non.1 b).1 (mem_non.1 d).1 hne a c (full_inter h hT b a)
          (full_inter h hT d c)
      -- the other supports are `{a, x, y}`, where `x` and `y` are the two positions outside of `T`
      have h3' : #((non G).erase T) ≤ 3 := by
        have hinj : #((non G).erase T) ≤ #T := by
          have : ∀ U ∈ (non G).erase T, #(T ∩ U) = 1 := by
            intro U hU
            obtain ⟨a, b⟩ := mem_erase.1 hU
            have e1 := full_inter h hT b a
            have e2 := card_union_add_card_inter T U
            have e3 : #(T ∪ U) ≤ 5 := by simpa using card_le_univ (T ∪ U)
            rw [hT3, (mem_non.1 b).1] at e2
            have e4 : #(T ∩ U) ≠ 3 := by
              intro e5
              have e6 : T ∩ U = T := eq_of_subset_of_card_le inter_subset_left (by omega)
              have e7 : T ∩ U = U :=
                eq_of_subset_of_card_le inter_subset_right (by rw [(mem_non.1 b).1]; omega)
              exact a (e7.symm.trans e6)
            have e5 := card_le_card (inter_subset_left (s₁ := T) (s₂ := U))
            omega
          have hd : (T.powersetCard 1).card = #T := by rw [card_powersetCard, Nat.choose_one_right]
          rw [← hd]
          apply card_le_card_of_injOn (fun U => T ∩ U)
          · intro U hU
            exact mem_coe.2 (mem_powersetCard.2 ⟨inter_subset_left, this U hU⟩)
          · intro U hU W hW heq
            by_contra hne
            simp only at heq
            have f1 := hall U hU W hW hne
            obtain ⟨a, b⟩ := mem_erase.1 (mem_coe.1 hU)
            have f2 : U \ T ⊆ Tᶜ := fun x hx => mem_compl.2 (mem_sdiff.1 hx).2
            have f3 : W \ T ⊆ Tᶜ := fun x hx => mem_compl.2 (mem_sdiff.1 hx).2
            have f4 : #Tᶜ = 2 := by rw [card_compl, Fintype.card_fin, hT3]
            have f5 : ∀ Z ∈ (non G).erase T, Z \ T = Tᶜ := by
              intro Z hZ
              apply eq_of_subset_of_card_le fun x hx => mem_compl.2 (mem_sdiff.1 hx).2
              have f6 := card_sdiff_add_card_inter Z T
              rw [inter_comm, this Z hZ, (mem_non.1 (mem_erase.1 hZ).2).1] at f6
              omega
            apply hne
            rw [← sdiff_union_inter U T, ← sdiff_union_inter W T, f5 U hU, f5 W hW,
              inter_comm U, inter_comm W, heq]
        omega
      have hc4 := card_erase_of_mem hTn
      have hc3 : #((non G).erase T) = 3 := by omega
      obtain ⟨U, V, W, hUV, hUW, hVW, he⟩ := card_eq_three.1 hc3
      have hU : U ∈ (non G).erase T := by rw [he]; simp
      have hV : V ∈ (non G).erase T := by rw [he]; simp
      have hW : W ∈ (non G).erase T := by rw [he]; simp
      have a1 := two_supports h (mem_of_mem_erase hU) (mem_of_mem_erase hV) hUV (hall U hU V hV hUV)
      have a2 := two_supports h (mem_of_mem_erase hU) (mem_of_mem_erase hW) hUW (hall U hU W hW hUW)
      have a3 := h.card_le hT3
      rw [sum_non, ← add_sum_erase _ _ hTn, he, sum_insert (by simp [hUV, hUW]), sum_pair hVW]
      omega

/-! ### Theorem 4 for `n ≥ 6` -/

theorem triples_upper (hn : 6 ≤ n) (h : Tri G) :
    ∑ T ∈ tri n, #(G T) ≤ 2 * n.choose 3 + 2 := by
  have h1 := emp_add_non (G := G)
  have h3 := three_full_le h
  have h4 := total h
  have h5 := (singles_le h).trans (g_two (by omega)).le
  suffices #(used G) + #(full G) ≤ #(emp G) by omega
  rcases hn.eq_or_lt with rfl | hn7
  · exact six h
  · have h2 := (Nat.mul_le_mul_right #(used G) (by omega : 4 ≤ n - 3)).trans (used_le h)
    omega

theorem exists_tri (n : ℕ) : ∃ G : Finset (Fin n) → Finset (Finset (Fin n)), Tri G ∧
    J n 3 2 = ∑ T ∈ tri n, #(G T) := by
  obtain ⟨G, a, b, c, d⟩ := exists_pushed (n := n) (k := 3) (D := 2) (by omega)
  exact ⟨G, ⟨a, b, c⟩, d⟩

/-- All signed triples with a plus at the position `z`. -/
def plusFam (z : Fin n) : Finset (Fin n) → Finset (Finset (Fin n)) := fun T =>
  if z ∈ T then (T.erase z).powerset else ∅

theorem plusFam_sub (z : Fin n) : ∀ T, ∀ X ∈ plusFam z T, X ⊆ T := by
  intro T X hX
  unfold plusFam at hX
  split_ifs at hX
  · exact (mem_powerset.1 hX).trans (erase_subset _ _)
  · exact absurd hX (notMem_empty _)

theorem plus_le (z : Fin n) : 4 * (n - 1).choose 2 ≤ J n 3 2 := by
  have hc : #(famOf 3 (plusFam z)) = 4 * (n - 1).choose 2 := by
    rw [card_famOf (plusFam_sub z)]
    have h1 : ∀ T ∈ (univ : Finset (Fin n)).powersetCard 3,
        #(plusFam z T) = if {z} ⊆ T then 4 else 0 := by
      intro T hT
      unfold plusFam
      simp only [singleton_subset_iff]
      split_ifs with hz
      · rw [card_powerset, card_erase_of_mem hz, (mem_powersetCard.1 hT).2]; norm_num
      · rfl
    rw [sum_congr rfl h1, ← sum_filter, sum_const, smul_eq_mul, mul_comm,
      card_between (subset_univ _) (by rw [card_singleton]; omega)]
    simp
  rw [← hc]
  apply le_J
  · intro v hv
    obtain ⟨T, X, hT, hX, rfl⟩ := mem_famOf.1 hv
    exact isSigned_vec (plusFam_sub z T X hX) hT
  · intro v hv w hw _ hd
    obtain ⟨T, X, hT, hX, rfl⟩ := mem_famOf.1 hv
    obtain ⟨T', Y, hT', hY, rfl⟩ := mem_famOf.1 hw
    rw [dot_vec (plusFam_sub z T X hX) (plusFam_sub z T' Y hY)] at hd
    have h1 := card_le_card (diff_subset T X T' Y)
    have h2 : #(T ∩ T') ≤ #T := card_le_card inter_subset_left
    have h3 : diff T X T' Y = T ∩ T' := eq_of_subset_of_card_le (diff_subset T X T' Y) (by
      push_cast at hd; omega)
    unfold plusFam at hX hY
    split_ifs at hX hY with a b
    · have hz : z ∈ diff T X T' Y := by rw [h3]; exact mem_inter.2 ⟨a, b⟩
      have hzX : z ∉ X := fun h => (mem_erase.1 (mem_powerset.1 hX h)).1 rfl
      have hzY : z ∉ Y := fun h => (mem_erase.1 (mem_powerset.1 hY h)).1 rfl
      exact (mem_filter.1 hz).2 (iff_of_false hzX hzY)
    all_goals simp_all

/-- On three positions no product is `-2`. -/
theorem three_ge : 8 ≤ J 3 3 2 := by
  have hc : #(famOf (n := 3) 3 fun T => T.powerset) = 8 := by
    rw [card_famOf fun T X h => mem_powerset.1 h, sum_congr rfl (g := fun _ => 8)]
    · simp
    · intro T hT
      rw [card_powerset, (mem_powersetCard.1 hT).2]; norm_num
  rw [← hc]
  apply le_J
  · intro v hv
    obtain ⟨T, X, hT, hX, rfl⟩ := mem_famOf.1 hv
    exact isSigned_vec (mem_powerset.1 hX) hT
  · intro v hv w hw _ hd
    obtain ⟨T, X, hT, hX, rfl⟩ := mem_famOf.1 hv
    obtain ⟨T', Y, hT', hY, rfl⟩ := mem_famOf.1 hw
    rw [dot_vec (mem_powerset.1 hX) (mem_powerset.1 hY)] at hd
    have e : ∀ Z : Finset (Fin 3), #Z = 3 → Z = univ := fun Z hZ =>
      eq_univ_of_card Z (by rw [hZ, Fintype.card_fin])
    rw [e T hT, e T' hT', inter_self, card_univ, Fintype.card_fin] at hd
    push_cast at hd
    omega

end SignedSets
