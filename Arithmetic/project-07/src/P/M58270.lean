module

public import P.M67777
public import P.M94940
public import P.M08489

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w826812

variable {ρ κ ρ' κ' : Type} {I : Finset w656522} {E : Finset ℝ} {q J : w473935 w656522} {ℓ : ℕ}

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : w911996 w656522 ρ κ}
  {s' : w911996 w656522 ρ' κ'}

theorem w788289 (hq : w676393 I E q) (hs : s.v225906 (v349236 I E)) (hs' : s'.v225906 (v349236 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : w911996 w656522 ρ₁ κ₁), t.v225906 (v349236 I E) →
      q (s.v078602 t) ≤ q (s'.v078602 t) + c) : v667774 (w511759 q) (v500975 hs) (v500975 hs') c := fun u =>
  u.v777704 fun ht => by
    rw [w019671, w019671, w287319 hq, w287319 hq]
    exact h _ ht

theorem w859952 (hs : s.v225906 (v349236 I E)) : ∃ (x : ρ → w142571 w656522) (β : ρ → ℝ) (hx : ∀ j, v349236 I E (x j)),
    ∀ q : w473935 w656522, w676393 I E q → v667774 (w511759 q) (v500975 (w120854 hx β)) (v500975 hs) 0 := by
  choose g hg using hs.2
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 _, fun q hq => w788289 hq _ _ fun t ht => ?_⟩
  have h : w788159 (w911996.v930599 (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hg i j).symm, fun _ => rfl, fun _ => rfl⟩
  rw [add_zero]
  exact w788159.le hq (w772941 (w120854 (fun j => hs.1 _) _) ht) (w772941 hs ht)
    (e := (Equiv.refl ρ).sumCongr (.refl _)) (h.v078602 (w788159.v419109 t))

theorem v287395 (hq : w676393 I E q) (hs : s.v225906 (v349236 I E)) (hs' : s'.v225906 (v349236 I E)) {p : Matrix ρ' ρ ℤ}
    {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1) (h₂ : p' * p = 1) (w573381 : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : v667774 (w511759 q) (v500975 hs') (v500975 hs) 0 := by
  classical
  refine w788289 hq _ _ fun t ht => ?_
  rw [add_zero]
  refine hq (s.v078602 t) (s'.v078602 t) (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1) (Matrix.fromBlocks m 0 0 1)
    (w772941 hs ht) (w772941 hs' ht) ?_ ?_ ?_ ?_
  · simp [Matrix.fromBlocks_multiply, h₁]
  · simp [Matrix.fromBlocks_multiply, h₂]
  · simp [w911996.v078602, w911996.v108763, Matrix.fromBlocks_multiply, w573381]
  · rintro (i | i) (i' | i') hi
    · exact hm i i' hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · obtain rfl : i = i' := by
        by_contra w713276
        exact hi (Matrix.one_apply_ne w713276)
      exact ⟨rfl, le_rfl⟩

theorem w589888 (hq : w676393 I E q) (w631905 : w152417 I E q) (hs : s.v225906 (v349236 I E)) (hs' : s'.v225906 (v349236 I E))
    {u : Matrix ρ κ' ℤ} (hu : (s.v108763 u s').v225906 (v349236 I E)) :
    v667774 (w511759 q) (v500975 (w772941 hs hs')) (v500975 hu) 0 := by
  refine w788289 hq _ _ fun {ρ₁ κ₁} _ _ _ t ht => ?_
  have hiso : w788159 ((s.v108763 u s').v078602 t) (s.v108763 (Matrix.fromCols u 0) (s'.v078602 t)) (Equiv.sumAssoc _ _ _)
      (Equiv.sumAssoc _ _ _) :=
    ⟨by rintro ((j | j) | j) ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl⟩
  have w573381 : (s.v108763 (Matrix.fromCols u 0) (s'.v078602 t)).v225906 (v349236 I E) := by
    refine ⟨(w772941 hs (w772941 hs' ht)).1, fun j => ?_⟩
    obtain ⟨i, hi⟩ := (w772941 hu ht).2 ((Equiv.sumAssoc _ _ _).symm j)
    refine ⟨Equiv.sumAssoc _ _ _ i, fun j' => ?_⟩
    obtain ⟨j', rfl⟩ := (Equiv.sumAssoc ρ ρ' ρ₁).surjective j'
    rw [← hiso.v, hi]
    simp only [Equiv.eq_symm_apply]
  rw [add_zero, (w736923 s s' t).eq hq (w772941 (w772941 hs hs') ht) (w772941 hs (w772941 hs' ht)),
    v463352.eq hq (w772941 hu ht) w573381 ⟨_, _, hiso⟩]
  exact w631905 _ _ _ hs (w772941 hs' ht) w573381

theorem w597670 [DecidableEq κ] (hprime : w935700 I E q ℓ) (hs : s.v225906 (v349236 I E))
    (hs' : s'.v225906 (v349236 I E)) {i : κ} (hi : (s.w680292 i ℓ 1).v225906 (v349236 I E)) :
    q ((s.w680292 i ℓ 1).v078602 s') = q (s.v078602 s') := by
  classical
  have e : (s.w680292 i ℓ 1).v078602 s' = (s.v078602 s').w680292 (.inl i) ℓ 1 := by
    simp only [w911996.v078602, w911996.v108763, w911996.w680292]
    congr 1
    · ext (j | j) (i' | i') <;> simp <;> rfl
    · ext (i' | i') <;> simp
  rw [e]
  exact hprime _ _ (w772941 hs hs') (e ▸ w772941 hi hs')

end rel

variable {Δ : w263970 I E →+ ℝ} (hΔ : ∀ a b c, v667774 (w511759 q) a b c → Δ a ≤ Δ b + c)

theorem w114916 (Δ : w263970 I E →+ ℝ) : w597304 I E (w188526 Δ) := fun s s' hs hs' => by
  beta_reduce
  rw [w074346 _ (w772941 hs hs'), w074346 _ hs, w074346 _ hs', ← w019671, map_add]

include hΔ

theorem w092355 (hq : w676393 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s₁ s₂ : w911996 w656522 ρ κ}
    (h₁ : s₁.v225906 (v349236 I E)) (h₂ : s₂.v225906 (v349236 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : w911996 w656522 ρ₁ κ₁), t.v225906 (v349236 I E) →
      q (s₁.v078602 t) = q (s₂.v078602 t) + c) : w188526 Δ s₁ = w188526 Δ s₂ + c := by
  have h₃ := hΔ _ _ _ (w788289 hq h₁ h₂ fun t ht => (h t ht).le)
  have h₄ := hΔ _ _ (-c) (w788289 hq h₂ h₁ fun t ht => by linarith [h t ht])
  rw [w074346 _ h₁, w074346 _ h₂]
  linarith

theorem w746764 (hq : w676393 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] {s₁ s₂ : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (h₁ : s₁.v225906 (v349236 I E)) (h₂ : s₂.v225906 (v349236 I E))
    (hs' : s'.v225906 (v349236 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : w911996 w656522 ρ₁ κ₁), t.v225906 (v349236 I E) →
      q (s₁.v078602 t) = q (s₂.v078602 t) + c) : w188526 Δ (s₁.v078602 s') = w188526 Δ (s₂.v078602 s') + c := by
  have e₁ : w188526 Δ (s₁.v078602 s') = w188526 Δ s₁ + w188526 Δ s' := w114916 Δ _ _ h₁ hs'
  have e₂ : w188526 Δ (s₂.v078602 s') = w188526 Δ s₂ + w188526 Δ s' := w114916 Δ _ _ h₂ hs'
  rw [e₁, e₂, w092355 hΔ hq h₁ h₂ h, add_right_comm]

theorem w291948 (hq : w676393 I E q) (hsub : w807630 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : w911996 w656522 ρ κ} (hs : s.v225906 (v349236 I E)) : w188526 Δ s ≤ q s := by
  have h : v667774 (w511759 q) (v500975 hs) 0 (q s) := fun u => u.v777704 fun ht => by
    rw [zero_add, w019671, w287319 hq, w287319 hq, add_comm]
    exact hsub _ _ hs ht
  rw [w074346 _ hs]
  simpa using hΔ _ _ _ h

theorem w631929 (hq : w079664 I E q J ℓ) (hsub : w807630 I E q) : w079664 I E (w188526 Δ) J ℓ where
  mono s s' p p' m hs hs' h₁ h₂ w573381 hm := by
    beta_reduce
    rw [w074346 _ hs, w074346 _ hs']
    simpa using hΔ _ _ _ (v287395 hq.mono hs hs' h₁ h₂ w573381 hm)
  w881442 s u s' hs hs' hu := by
    beta_reduce
    rw [w074346 _ (w772941 hs hs'), w074346 _ hu]
    simpa using hΔ _ _ _ (w589888 hq.mono hq.w881442 hs hs' hu)
  prime s i hs hi := by
    simpa using w092355 hΔ hq.mono hi hs (c := 0) fun t ht => by rw [w597670 hq.prime hs ht hi, add_zero]
  move s s' g hs hs' hg := by
    have w573381 : (s.w809305 (w142571.move g)).v225906 (v349236 I E) := ⟨fun i => w459963 (hs.1 i) hg, hs.2⟩
    simpa using w746764 hΔ hq.mono w573381 hs hs' (c := 0) fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm
  context s s' I₁ I₂ x' hs hs' hon hx hx' hd h₁ h₂ := by
    have w573381 : (s.w809305 fun x => x.add x').v225906 (v349236 I E) := ⟨fun i => w535423 (hs.1 i) hx, hs.2⟩
    simpa using w746764 hΔ hq.mono w573381 hs hs' (c := 0) fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht hon hx hx' hd h₁ h₂).trans (add_zero _).symm
  raise s s' c hs hs' :=
    w746764 hΔ hq.mono (s₁ := s.w232864 fun i => s.β i + c) hs hs hs' fun t ht => hq.raise s t c hs ht
  le s hs := (w291948 hΔ hq.mono hsub hs).trans (hq.le s hs)

end w357961.v174784.w826812
