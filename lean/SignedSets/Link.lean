import SignedSets.Shadow

/-!
# Two inequalities for cross-intersecting families

`B ⊆ A` are families of `r`-element subsets of a ground set `E`, and every member of `A` meets every
member of `B`.
-/
open Finset
namespace SignedSets
variable {α : Type*} [DecidableEq α]

/-- The complements of the members of `𝒜` in `E`. -/
def compl' (E : Finset α) (𝒜 : Finset (Finset α)) : Finset (Finset α) := 𝒜.image (E \ ·)

theorem card_compl' {E : Finset α} {𝒜 : Finset (Finset α)} (h : ∀ P ∈ 𝒜, P ⊆ E) :
    #(compl' E 𝒜) = #𝒜 := by
  apply card_image_of_injOn
  intro X hX Y hY he
  simp only at he
  rw [← Finset.sdiff_sdiff_eq_self (h X hX), ← Finset.sdiff_sdiff_eq_self (h Y hY), he]

/-- The sets with `t` elements in `E` that are disjoint from a member of `𝒜`. -/
theorem mem_shade_compl' {E : Finset α} {𝒜 : Finset (Finset α)} {t : ℕ} {S : Finset α} :
    S ∈ shade t (compl' E 𝒜) ↔ ∃ P ∈ 𝒜, S ⊆ E ∧ Disjoint S P ∧ #S = t := by
  simp only [mem_shade, compl', mem_image]
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, h1, h2⟩
    exact ⟨P, hP, h1.trans sdiff_subset, disjoint_of_subset_left h1 sdiff_disjoint, h2⟩
  · rintro ⟨P, hP, h1, h2, h3⟩
    refine ⟨_, ⟨P, hP, rfl⟩, ?_, h3⟩
    intro x hx
    exact mem_sdiff.2 ⟨h1 hx, disjoint_left.1 h2 hx⟩

/-- If two members have at least `r - s` common elements, many sets with `s + 1` elements are
disjoint from a member. -/
theorem shade_compl'_ge {E : Finset α} {𝒜 : Finset (Finset α)} {r s : ℕ}
    (hsub : ∀ P ∈ 𝒜, P ⊆ E ∧ #P = r) (hs : s < #E - r)
    (hd : ∀ P ∈ 𝒜, ∀ Q ∈ 𝒜, #(Q \ P) ≤ s) :
    (#E - r) * #𝒜 ≤ (s + 1) * #(shade (s + 1) (compl' E 𝒜)) := by
  rw [← card_compl' fun P hP => (hsub P hP).1]
  apply card_mul_le_card_shade hs
  · intro X hX
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hX
    rw [card_sdiff_of_subset (hsub P hP).1, (hsub P hP).2]
  · intro X hX Y hY
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hX
    obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hY
    refine (card_le_card ?_).trans (hd P hP Q hQ)
    intro x hx
    simp only [mem_sdiff, not_and, not_not] at hx ⊢
    exact ⟨hx.2 hx.1.1, hx.1.2⟩

/-- Counting pairs of an `R`-element member and an `s`-element subset. -/
theorem shade_regular {E : Finset α} {𝒜 : Finset (Finset α)} {R s : ℕ} (hsR : s ≤ R)
    (h : ∀ X ∈ 𝒜, X ⊆ E ∧ #X = R) :
    #𝒜 * R.choose s ≤ #(shade s 𝒜) * (#E - s).choose (R - s) := by
  apply card_mul_le_card_mul (fun X S => S ⊆ X)
  · intro X hX
    rw [← (h X hX).2, ← card_powersetCard]
    apply card_le_card
    intro S hS
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
    exact mem_filter.2 ⟨mem_shade.2 ⟨X, hX, h1, h2⟩, h1⟩
  · intro S hS
    obtain ⟨X₀, hX₀, h1, h2⟩ := mem_shade.1 hS
    rw [← h2, ← card_between (h1.trans (h X₀ hX₀).1) (by omega)]
    apply card_le_card
    intro X hX
    obtain ⟨h3, h4⟩ := mem_filter.1 hX
    exact mem_filter.2 ⟨mem_powersetCard.2 (h X h3), h4⟩

/-- The inequality for many positions. -/
theorem link_big {E : Finset α} {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) (hE : (c + 1) * r ≤ #E)
    {A B : Finset (Finset α)} (hA : A ⊆ E.powersetCard r) (hBA : B ⊆ A)
    (hx : ∀ P ∈ B, ∀ Q ∈ A, ¬ Disjoint P Q) : #A + c * #B ≤ (#E).choose r := by
  have hmem : ∀ P ∈ B, P ⊆ E ∧ #P = r := fun P hP => mem_powersetCard.1 (hA (hBA hP))
  have h2r : 2 * r ≤ #E := le_trans (Nat.mul_le_mul_right _ (by omega)) hE
  have h1 := shade_compl'_ge (s := r - 1) hmem (by omega) (by
    intro P hP Q hQ
    have : (Q ∩ P).Nonempty := by
      rw [← not_disjoint_iff_nonempty_inter]; exact hx Q hQ P (hBA hP)
    have h3 := card_sdiff_add_card_inter Q P
    rw [(hmem Q hQ).2] at h3
    have := card_pos.2 this
    omega)
  rw [Nat.sub_add_cancel hr] at h1
  have h2 : #A + #(shade r (compl' E B)) ≤ (#E).choose r := by
    rw [← card_powersetCard, ← card_union_of_disjoint]
    · apply card_le_card (union_subset hA _)
      intro S hS
      obtain ⟨P, _, a, _, b⟩ := mem_shade_compl'.1 hS
      exact mem_powersetCard.2 ⟨a, b⟩
    · rw [disjoint_left]
      intro S hS hS'
      obtain ⟨P, hP, _, b, _⟩ := mem_shade_compl'.1 hS'
      exact hx P hP S hS b.symm
  have h3 : c * r ≤ #E - r := by rw [add_mul, one_mul] at hE; omega
  have h4 : r * (c * #B) ≤ r * #(shade r (compl' E B)) := by
    calc r * (c * #B) = c * r * #B := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ h3).trans h1
  have := Nat.le_of_mul_le_mul_left h4 hr
  omega

/-- The arithmetic at the end of `link_small`. -/
theorem link_arith {p u a₀ b₀ a₁ b₁ N x y : ℤ} (hp : 3 ≤ p) (h1 : p ≤ u) (h2 : u ≤ p * (p - 1))
    (hb : 0 ≤ b₀) (hX : a₁ + x ≤ N) (hY : b₁ + x ≤ N) (hY' : b₁ + y ≤ N)
    (hx : (u - 1) * b₀ ≤ (p - 2) * x) (hy : (p - 1) * a₀ ≤ u * y) :
    u * (a₀ + a₁ + p * (b₀ + b₁)) + p * b₀ ≤ u * ((p + 1) * N) := by
  set X := N - a₁ with hXd
  set Y := N - b₁ with hYd
  have hu : 0 < u := by linarith
  have hXx : x ≤ X := by linarith
  have hYx : x ≤ Y := by linarith
  have hYy : y ≤ Y := by linarith
  suffices h : u * a₀ + (u * p + p) * b₀ ≤ u * X + u * p * Y by
    have e1 : a₁ = N - X := by rw [hXd]; ring
    have e2 : b₁ = N - Y := by rw [hYd]; ring
    rw [e1, e2]; linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hA : (p - 1) * (u * a₀) ≤ u * u * Y := by
    calc (p - 1) * (u * a₀) = u * ((p - 1) * a₀) := by ring
      _ ≤ u * (u * y) := by gcongr
      _ ≤ u * (u * Y) := by gcongr
      _ = _ := by ring
  have hw : 0 ≤ p * (p - 1) - u := by linarith
  have hB : u * (p * p - 1 - u) * x ≤ (p - 1) * (u * X) + ((p - 1) * (u * p) - u * u) * Y := by
    have e1 : (p - 1) * (u * x) ≤ (p - 1) * (u * X) := by gcongr
    have e2 : (u * (p * (p - 1) - u)) * x ≤ (u * (p * (p - 1) - u)) * Y :=
      mul_le_mul_of_nonneg_left hYx (mul_nonneg hu.le hw)
    linarith
  have hpoly : p * (u + 1) * (p - 1) * (p - 2) ≤ u * (p * p - 1 - u) * (u - 1) := by
    have e1 : (p - 1) * (p * p - p - 1) ≤ (u - 1) * (p * p - 1 - u) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) hw]
    have e2 : p * (u + 1) * (p - 2) ≤ u * (p * p - p - 1) := by nlinarith
    calc p * (u + 1) * (p - 1) * (p - 2) = (p - 1) * (p * (u + 1) * (p - 2)) := by ring
      _ ≤ (p - 1) * (u * (p * p - p - 1)) := by gcongr
      _ = u * ((p - 1) * (p * p - p - 1)) := by ring
      _ ≤ u * ((u - 1) * (p * p - 1 - u)) := by gcongr
      _ = _ := by ring
  have hC : (p - 2) * ((p - 1) * ((u * p + p) * b₀)) ≤ (p - 2) * (u * (p * p - 1 - u) * x) := by
    have hq : 0 ≤ u * (p * p - 1 - u) := mul_nonneg hu.le (by nlinarith)
    calc (p - 2) * ((p - 1) * ((u * p + p) * b₀)) = p * (u + 1) * (p - 1) * (p - 2) * b₀ := by ring
      _ ≤ u * (p * p - 1 - u) * (u - 1) * b₀ := by gcongr
      _ = u * (p * p - 1 - u) * ((u - 1) * b₀) := by ring
      _ ≤ u * (p * p - 1 - u) * ((p - 2) * x) := mul_le_mul_of_nonneg_left hx hq
      _ = _ := by ring
  have hC' := le_of_mul_le_mul_left hC hp2
  refine le_of_mul_le_mul_left ?_ hp1
  linarith

/-- The inequality for few positions. Here the sets have `p - 1` elements, the ground set has the
special element `z`, and the families are shifted towards `z`. -/
theorem link_small {E : Finset α} {z : α} {p u : ℕ} (hp : 3 ≤ p) (hz : z ∉ E) (hE : #E + 2 = u + p)
    (h1 : p ≤ u) (h2 : u ≤ p * (p - 1)) {A B : Finset (Finset α)}
    (hA : A ⊆ (insert z E).powersetCard (p - 1)) (hBA : B ⊆ A)
    (hx : ∀ P ∈ B, ∀ Q ∈ A, ¬ Disjoint P Q)
    (hs : ∀ P ∈ B, z ∉ P → ∀ x ∈ P, insert z (P.erase x) ∈ B) :
    u * (#A + p * #B) + p * #(B.filter (z ∉ ·)) ≤ u * ((p + 1) * (#E).choose (p - 2)) := by
  set U := E.powersetCard (p - 2) with hU
  have hUc : #U = (#E).choose (p - 2) := card_powersetCard _ _
  -- the members with `z`, written without it
  have hsplit : ∀ C ⊆ (insert z E).powersetCard (p - 1),
      #C = #(C.filter (z ∉ ·)) + #(U.filter fun S => insert z S ∈ C) := by
    intro C hC
    rw [← card_filter_add_card_filter_not (s := C) (z ∉ ·)]
    congr 1
    symm
    apply card_nbij' (insert z) (·.erase z)
    · intro S hS
      simp only [coe_filter, Set.mem_ofPred_eq] at hS ⊢
      exact ⟨hS.2, by simp⟩
    · intro P hP
      simp only [coe_filter, Set.mem_ofPred_eq, not_not] at hP ⊢
      obtain ⟨a, b⟩ := mem_powersetCard.1 (hC hP.1)
      refine ⟨mem_powersetCard.2 ⟨?_, ?_⟩, by rw [insert_erase hP.2]; exact hP.1⟩
      · intro x hx
        obtain ⟨c, d⟩ := mem_erase.1 hx
        exact (mem_insert.1 (a d)).resolve_left c
      · rw [card_erase_of_mem hP.2, b]; omega
    · intro S hS
      simp only [coe_filter, Set.mem_ofPred_eq] at hS
      exact erase_insert fun h => hz ((mem_powersetCard.1 hS.1).1 h)
    · intro P hP
      simp only [coe_filter, Set.mem_ofPred_eq, not_not] at hP
      exact insert_erase hP.2
  set A₀ := A.filter (z ∉ ·)
  set B₀ := B.filter (z ∉ ·)
  set A₁ := U.filter fun S => insert z S ∈ A
  set B₁ := U.filter fun S => insert z S ∈ B
  have hA₀ : ∀ P ∈ A₀, P ⊆ E ∧ #P = p - 1 := by
    intro P hP
    obtain ⟨a, b⟩ := mem_filter.1 hP
    obtain ⟨c, d⟩ := mem_powersetCard.1 (hA a)
    exact ⟨fun x hx => (mem_insert.1 (c hx)).resolve_left fun h => b (h ▸ hx), d⟩
  have hB₀ : ∀ P ∈ B₀, P ∈ A₀ := fun P hP =>
    mem_filter.2 ⟨hBA (mem_filter.1 hP).1, (mem_filter.1 hP).2⟩
  -- two members of `B` without `z` have at least two common elements
  have htwo : ∀ P ∈ B₀, ∀ Q ∈ B₀, #(Q \ P) ≤ p - 3 := by
    intro P hP Q hQ
    by_contra hcon
    have h3 := card_sdiff_add_card_inter Q P
    rw [(hA₀ Q (hB₀ Q hQ)).2] at h3
    have h4 : #(Q ∩ P) ≤ 1 := by omega
    obtain ⟨hQB, hQz⟩ := mem_filter.1 hQ
    obtain ⟨hPB, hPz⟩ := mem_filter.1 hP
    obtain ⟨x, hx1⟩ : (Q ∩ P).Nonempty := by
      rw [← not_disjoint_iff_nonempty_inter]; exact hx Q hQB P (hBA hPB)
    have hx2 := mem_inter.1 hx1
    refine hx _ (hs Q hQB hQz x hx2.1) P (hBA hPB) ?_
    rw [disjoint_left]
    intro y hy hyP
    rcases mem_insert.1 hy with rfl | hy
    · exact hPz hyP
    · obtain ⟨c, d⟩ := mem_erase.1 hy
      exact c (card_le_one.1 h4 y (mem_inter.2 ⟨d, hyP⟩) x hx1)
  set X := shade (p - 2) (compl' E B₀)
  set Y := shade (p - 2) (compl' E A₀)
  have hXU : X ⊆ U := fun S hS => by
    obtain ⟨_, _, a, _, b⟩ := mem_shade_compl'.1 hS
    exact mem_powersetCard.2 ⟨a, b⟩
  have hYU : Y ⊆ U := fun S hS => by
    obtain ⟨_, _, a, _, b⟩ := mem_shade_compl'.1 hS
    exact mem_powersetCard.2 ⟨a, b⟩
  have hdis : ∀ S P : Finset α, Disjoint S P → z ∉ P → Disjoint (insert z S) P :=
    fun S P h hzP => disjoint_insert_left.2 ⟨hzP, h⟩
  have c1 : #A₁ + #X ≤ #U := by
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) hXU)
    · rw [disjoint_left]
      intro S hS hS'
      obtain ⟨P, hP, _, b, _⟩ := mem_shade_compl'.1 hS'
      obtain ⟨hPB, hPz⟩ := mem_filter.1 hP
      exact hx P hPB _ (mem_filter.1 hS).2 (hdis S P b hPz).symm
  have c2 : #B₁ + #Y ≤ #U := by
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) hYU)
    · rw [disjoint_left]
      intro S hS hS'
      obtain ⟨P, hP, _, b, _⟩ := mem_shade_compl'.1 hS'
      obtain ⟨hPA, hPz⟩ := mem_filter.1 hP
      exact hx _ (mem_filter.1 hS).2 P hPA (hdis S P b hPz)
  have c3 : #X ≤ #Y := card_le_card fun S hS => by
    obtain ⟨P, hP, a⟩ := mem_shade_compl'.1 hS
    exact mem_shade_compl'.2 ⟨P, hB₀ P hP, a⟩
  have c4 : (u - 1) * #B₀ ≤ (p - 2) * #X := by
    have := shade_compl'_ge (E := E) (𝒜 := B₀) (r := p - 1) (s := p - 3)
      (fun P hP => hA₀ P (hB₀ P hP)) (by omega) htwo
    rwa [show #E - (p - 1) = u - 1 by omega, show p - 3 + 1 = p - 2 by omega] at this
  have c5 : (p - 1) * #A₀ ≤ u * #Y := by
    have h := shade_regular (E := E) (𝒜 := compl' E A₀) (R := u - 1) (s := p - 2) (by omega) (by
      intro X hX
      obtain ⟨P, hP, rfl⟩ := mem_image.1 hX
      refine ⟨sdiff_subset, ?_⟩
      rw [card_sdiff_of_subset (hA₀ P hP).1, (hA₀ P hP).2]; omega)
    rw [card_compl' fun P hP => (hA₀ P hP).1, show #E - (p - 2) = u by omega,
      show u - 1 - (p - 2) = u - (p - 1) by omega, Nat.choose_symm (by omega : p - 1 ≤ u)] at h
    have h3 : u * (u - 1).choose (p - 2) = u.choose (p - 1) * (p - 1) := by
      have := Nat.add_one_mul_choose_eq (u - 1) (p - 2)
      rwa [show u - 1 + 1 = u by omega, show p - 2 + 1 = p - 1 by omega] at this
    have hpos : 0 < (u - 1).choose (p - 2) := Nat.choose_pos (by omega)
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (u - 1).choose (p - 2) * ((p - 1) * #A₀)
        = (p - 1) * (#A₀ * (u - 1).choose (p - 2)) := by ring
      _ ≤ (p - 1) * (#Y * u.choose (p - 1)) := Nat.mul_le_mul_left _ h
      _ = #Y * (u.choose (p - 1) * (p - 1)) := by ring
      _ = _ := by rw [← h3]; ring
  rw [hsplit A hA, hsplit B (hBA.trans hA), ← hUc]
  have := link_arith (p := p) (u := u) (a₀ := #A₀) (b₀ := #B₀) (a₁ := #A₁) (b₁ := #B₁) (N := #U)
    (x := #X) (y := #Y) (by exact_mod_cast hp) (by exact_mod_cast h1)
    (by have := h2; zify [show 1 ≤ p by omega] at this; exact this) (by positivity)
    (by exact_mod_cast c1) (by have : #B₁ + #X ≤ #U := by omega
                               exact_mod_cast this) (by exact_mod_cast c2)
    (by zify [show 1 ≤ u by omega, show 2 ≤ p by omega] at c4; exact c4)
    (by zify [show 1 ≤ p by omega] at c5; exact c5)
  exact_mod_cast this

end SignedSets
