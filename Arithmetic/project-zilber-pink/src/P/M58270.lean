module

public import P.M67777
public import P.M94940
public import P.M08489

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w826812

variable {ρ κ ρ' κ' : Type} {I : Finset w656522} {E : Finset ℝ} {q J : w473935 w656522} {ℓ : ℕ}

private theorem v463352.valid [DecidableEq ρ] [DecidableEq ρ'] {Q : w142571 w656522 → Prop}
    {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (hI : v463352 s s') (hs : s.v225906 Q) : s'.v225906 Q := by
  obtain ⟨e, g, h⟩ := hI
  refine ⟨fun i => by simpa [h.x] using hs.1 (g.symm i), fun j => ?_⟩
  obtain ⟨i, hi⟩ := hs.2 (e.symm j)
  exact ⟨g i, fun j' => by simpa [h.v] using hi (e.symm j')⟩

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'}

theorem w788289 (hq : w676393 I E q) (hs : s.v225906 (v349236 I E)) (hs' : s'.v225906 (v349236 I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : w911996 w656522 ρ₁ κ₁), t.v225906 (v349236 I E) → q (s.v078602 t) ≤ q (s'.v078602 t) + c) :
    v667774 (w511759 q) (v500975 hs) (v500975 hs') c := fun u => w263970.v777704 u fun ht => by
  rw [w019671, w019671, w287319 hq, w287319 hq]
  exact h _ ht

theorem w859952 (hs : s.v225906 (v349236 I E)) : ∃ (x : ρ → w142571 w656522) (β : ρ → ℝ)
    (hx : ∀ j, v349236 I E (x j)),
    ∀ q : w473935 w656522, w676393 I E q → v667774 (w511759 q) (v500975 (w120854 hx β)) (v500975 hs) 0 := by
  choose g hg using hs.2
  have hA : w788159 (w911996.v930599 (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => ((hg i j).trans Matrix.one_apply.symm).symm, fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 (g j),
    fun q hq => w788289 hq _ hs fun t ht => ?_⟩
  rw [add_zero]
  exact w788159.le (e := .sumCongr (.refl _) (.refl _)) hq
    (w772941 (w120854 (fun j => hs.1 (g j)) _) ht) (w772941 hs ht) (hA.v078602 (.v419109 t))

theorem v287395 (hq : w676393 I E q) (hs : s.v225906 (v349236 I E)) (hs' : s'.v225906 (v349236 I E))
    {p : Matrix ρ' ρ ℤ} {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1)
    (h₂ : p' * p = 1) (w573381 : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) :
    v667774 (w511759 q) (v500975 hs') (v500975 hs) 0 := by
  refine w788289 hq hs' hs fun t ht => ?_
  classical
  rw [add_zero]
  refine hq _ _ (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1)
    (Matrix.fromBlocks m 0 0 1) (w772941 hs ht) (w772941 hs' ht) ?_ ?_ ?_ ?_
  iterate 3 simp [Matrix.fromBlocks_multiply, h₁, h₂, w911996.v078602, w911996.v108763, w573381]
  · rintro (i | i) (i' | i') h
    · exact hm i i' h
    · exact (h rfl).elim
    · exact (h rfl).elim
    · obtain rfl : i = i' := by by_contra w713276; exact h (Matrix.one_apply_ne w713276)
      exact ⟨rfl, le_rfl⟩

theorem w589888 (hq : w676393 I E q) (w631905 : w152417 I E q) (hs : s.v225906 (v349236 I E))
    (hs' : s'.v225906 (v349236 I E)) {u : Matrix ρ κ' ℤ} (hu : (s.v108763 u s').v225906 (v349236 I E)) :
    v667774 (w511759 q) (v500975 (w772941 hs hs')) (v500975 hu) 0 := by
  refine w788289 hq _ hu fun t ht => ?_
  have hA : v463352 ((s.v108763 u s').v078602 t) (s.v108763 (Matrix.fromCols u 0) (s'.v078602 t)) :=
    ⟨Equiv.sumAssoc _ _ _, Equiv.sumAssoc _ _ _, by rintro ((j | j) | j) ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl⟩
  have hB := hA.valid (w772941 hu ht)
  rw [add_zero, v463352.eq hq (w772941 (w772941 hs hs') ht) (w772941 hs (w772941 hs' ht))
    (w736923 s s' t), v463352.eq hq (w772941 hu ht) hB hA]
  exact w631905 _ _ _ hs (w772941 hs' ht) hB

theorem w597670 [DecidableEq κ] (hprime : w935700 I E q ℓ) (hs : s.v225906 (v349236 I E))
    (hs' : s'.v225906 (v349236 I E)) {i : κ} (hi : (s.w680292 i ℓ 1).v225906 (v349236 I E)) :
    q ((s.w680292 i ℓ 1).v078602 s') = q (s.v078602 s') := by
  classical
  have e : (s.w680292 i ℓ 1).v078602 s' = (s.v078602 s').w680292 (.inl i) ℓ 1 := by
    simp only [w911996.v078602, w911996.v108763, w911996.w680292]
    congr 1 <;> funext j <;> rcases j with j | j <;> try (funext k; rcases k with k | k)
    all_goals simp [Matrix.fromBlocks]
  rw [e]
  exact hprime _ _ (w772941 hs hs') (e ▸ w772941 hi hs')

end rel

variable {Δ : w263970 I E →+ ℝ} (hΔ : ∀ a b c, v667774 (w511759 q) a b c → Δ a ≤ Δ b + c)

theorem w114916 (Δ : w263970 I E →+ ℝ) : w597304 I E (w188526 Δ) := by
  intro _ _ _ _ _ _ _ _ _ _ s s' hs hs'
  beta_reduce
  rw [w074346 _ hs, w074346 _ hs', w074346 _ (w772941 hs hs'),
    ← map_add, w019671]

include hΔ

theorem w092355 (hq : w676393 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s₁ s₂ : w911996 w656522 ρ κ} (h₁ : s₁.v225906 (v349236 I E)) (h₂ : s₂.v225906 (v349236 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : w911996 w656522 ρ₁ κ₁),
      t.v225906 (v349236 I E) → q (s₁.v078602 t) = q (s₂.v078602 t) + c) :
    w188526 Δ s₁ = w188526 Δ s₂ + c := by
  rw [w074346 _ h₁, w074346 _ h₂]
  refine le_antisymm (hΔ _ _ _ (w788289 hq h₁ h₂ fun t ht => (h t ht).le)) ?_
  have := hΔ _ _ _ (w788289 hq h₂ h₁ (c := -c) fun t ht => by linarith [h t ht])
  linarith

theorem w746764 (hq : w676393 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s₁ s₂ : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'}
    (h₁ : s₁.v225906 (v349236 I E)) (h₂ : s₂.v225906 (v349236 I E)) (hs' : s'.v225906 (v349236 I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : w911996 w656522 ρ₁ κ₁), t.v225906 (v349236 I E) → q (s₁.v078602 t) = q (s₂.v078602 t) + c) :
    w188526 Δ (s₁.v078602 s') = w188526 Δ (s₂.v078602 s') + c := by
  linarith [w114916 Δ _ _ h₁ hs', w114916 Δ _ _ h₂ hs', w092355 hΔ hq h₁ h₂ h]

theorem w291948 (hq : w676393 I E q) (hsub : w807630 I E q) [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : w911996 w656522 ρ κ} (hs : s.v225906 (v349236 I E)) : w188526 Δ s ≤ q s := by
  have h := hΔ (v500975 hs) 0 (q s) fun u => w263970.v777704 u fun ht => by
    rw [w019671, w263970.v383019, w287319 hq, w287319 hq, add_comm]
    exact hsub _ _ hs ht
  rw [w074346 _ hs]
  simpa using h

theorem w631929 (hq : w079664 I E q J ℓ) (hsub : w807630 I E q) : w079664 I E (w188526 Δ) J ℓ where
  mono := by
    intro _ _ _ _ _ _ _ _ _ _ s s' p p' m hs hs' h₁ h₂ w573381 hm
    simpa [w074346 _ hs, w074346 _ hs'] using hΔ _ _ _ (v287395 hq.mono hs hs' h₁ h₂ w573381 hm)
  w881442 := by
    intro _ _ _ _ _ _ _ _ _ _ s u s' hs hs' hu
    simpa [w074346 _ hu, w074346 _ (w772941 hs hs')] using
      hΔ _ _ _ (w589888 hq.mono hq.w881442 hs hs' hu)
  prime := by
    intro _ _ _ _ _ _ s i hs hi
    exact (w092355 hΔ hq.mono hi hs fun t ht =>
      (w597670 hq.prime hs ht hi).trans (add_zero _).symm).trans (add_zero _)
  move := by
    intro _ _ _ _ _ _ _ _ _ _ s s' g hs hs' hg
    refine (w746764 hΔ hq.mono ?_ hs hs' fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm).trans (add_zero _)
    exact ⟨fun i => w459963 (hs.1 i) hg, hs.2⟩
  context := by
    intro _ _ _ _ _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h₁ hx' h₂ hI hI₁ hI₂
    refine (w746764 hΔ hq.mono ?_ hs hs' fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht h₁ hx' h₂ hI hI₁ hI₂).trans (add_zero _).symm).trans
      (add_zero _)
    exact ⟨fun i => w535423 (hs.1 i) hx', hs.2⟩
  raise := by
    intro _ _ _ _ _ _ _ _ _ _ s s' c hs hs'
    refine w746764 hΔ hq.mono ?_ hs hs' fun t ht => hq.raise s t c hs ht
    exact hs
  le := by
    intro _ _ _ _ _ s hs
    exact (w291948 hΔ hq.mono hsub hs).trans (hq.le s hs)

end w357961.v174784.w826812
