module

public import P.M30288

@[expose] public section

noncomputable section
namespace w357961.v174784.w826812

variable {ρ κ ρ' κ' w103635 w976281 : Type} {I : Finset w656522} {E : Finset ℝ}

theorem w772941 [DecidableEq ρ] [DecidableEq ρ'] {Q : w142571 w656522 → Prop} {s : w911996 w656522 ρ κ}
    {s' : w911996 w656522 ρ' κ'}
    (hs : s.v225906 Q) (hs' : s'.v225906 Q) : (s.v078602 s').v225906 Q := by
  refine ⟨by rintro (i | i) <;> [exact hs.1 i; exact hs'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, by rintro (_ | _) <;> simp [w911996.v078602, w911996.v108763, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, by rintro (_ | _) <;> simp [w911996.v078602, w911996.v108763, hi]⟩

theorem w120854 [DecidableEq ρ] {Q : w142571 w656522 → Prop} {x : ρ → w142571 w656522} (hx : ∀ j, Q (x j))
    (β : ρ → ℝ) :
    (w911996.v930599 x β).v225906 Q := by
  exact ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

structure w788159 (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') (e : ρ → ρ') (g : κ → κ') : Prop where
  v : ∀ j i, s.v j i = s'.v (e j) (g i)
  x : ∀ i, s.x i = s'.x (g i)
  β : ∀ i, s.β i = s'.β (g i)

theorem w788159.v078602 {ρ₁ κ₁ w324444 w750405 : Type} {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} {t : w911996 w656522 ρ₁ κ₁}
    {t' : w911996 w656522 w324444 w750405} {e : ρ → ρ'} {g : κ → κ'} {e₁ : ρ₁ → w324444} {g₁ : κ₁ → w750405}
    (h : w788159 s s' e g)
    (h₁ : w788159 t t' e₁ g₁) : w788159 (s.v078602 t) (s'.v078602 t') (Sum.map e e₁) (Sum.map g g₁) := by
  constructor <;> (rintro (_ | _) <;> try rintro (_ | _)) <;>
    simp [w911996.v078602, w911996.v108763, h.v, h₁.v, h.x, h₁.x, h.β, h₁.β]

theorem w788159.v419109 (s : w911996 w656522 ρ κ) : w788159 s s id id := by
  exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem w788159.le [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : w473935 w656522} (hf : w676393 I E f) {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (hs : s.v225906
    (v349236 I E))
    (hs' : s'.v225906 (v349236 I E)) {e : ρ ≃ ρ'} {g : κ → κ'} (h : w788159 s s' e g) : f s ≤ f s' := by
  classical
  refine hf s' s ((1 : Matrix ρ' ρ' ℤ).submatrix e (Equiv.refl ρ'))
    ((1 : Matrix ρ' ρ' ℤ).submatrix (Equiv.refl ρ') e)
    ((1 : Matrix κ' κ' ℤ).submatrix (Equiv.refl κ') g) hs' hs ?_ ?_ ?_ fun i' i hq => ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
    ext j i
    exact h.v j i
  · simp [Matrix.one_apply] at hq
    subst hq
    exact ⟨(h.x i).symm, (h.β i).le⟩

def v463352 (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') : Prop := ∃ (e : ρ ≃ ρ') (g : κ ≃ κ'), w788159 s s' e g

theorem v463352.v419109 (s : w911996 w656522 ρ κ) : v463352 s s := by
  exact ⟨.refl _, .refl _, .v419109 s⟩

theorem v463352.symm {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (h : v463352 s s') : v463352 s' s := by
  obtain ⟨e, g, h⟩ := h
  exact ⟨e.symm, g.symm, by constructor <;> simp [h.v, h.x, h.β]⟩

theorem v463352.trans {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} {s'' : w911996 w656522 w103635 w976281} (h : v463352 s s')
    (h' : v463352 s' s'') :
    v463352 s s'' := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e', g', h'⟩ := h'
  exact ⟨e.trans e', g.trans g', fun j i => (h.v j i).trans (h'.v _ _),
    fun i => (h.x i).trans (h'.x _), fun i => (h.β i).trans (h'.β _)⟩

theorem v463352.v078602 {ρ₁ κ₁ w324444 w750405 : Type} {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} {t : w911996 w656522 ρ₁ κ₁}
    {t' : w911996 w656522 w324444 w750405} (h : v463352 s s') (h₁ : v463352 t t') : v463352 (s.v078602 t) (s'.v078602 t') := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e₁, g₁, h₁⟩ := h₁
  exact ⟨e.sumCongr e₁, g.sumCongr g₁, h.v078602 h₁⟩

theorem w401538 (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') : v463352 (s.v078602 s') (s'.v078602 s) := by
  exact ⟨.sumComm _ _, .sumComm _ _, by rintro (_ | _) (_ | _) <;> rfl, by rintro (_ | _) <;> rfl,
    by rintro (_ | _) <;> rfl⟩

theorem w736923 (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') (s'' : w911996 w656522 w103635 w976281) :
    v463352 ((s.v078602 s').v078602 s'') (s.v078602 (s'.v078602 s'')) := by
  exact ⟨.sumAssoc _ _ _, .sumAssoc _ _ _, by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl,
    by rintro ((_ | _) | _) <;> rfl, by rintro ((_ | _) | _) <;> rfl⟩

def v509967 : w911996 w656522 Empty Empty := w911996.v930599 Empty.elim Empty.elim

theorem w379920 {Q : w142571 w656522 → Prop} : v509967.v225906 Q := by
  exact ⟨nofun, nofun⟩

theorem w100255 (s : w911996 w656522 ρ κ) : v463352 (v509967.v078602 s) s := by
  exact ⟨.emptySum _ _, .emptySum _ _,
    by rintro (_ | _) (_ | _) <;> first | rfl | exact ‹Empty›.elim,
    by rintro (i | _) <;> [exact i.elim; rfl], by rintro (i | _) <;> [exact i.elim; rfl]⟩

theorem v463352.eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : w473935 w656522} (hf : w676393 I E f) {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (hs : s.v225906
    (v349236 I E))
    (hs' : s'.v225906 (v349236 I E)) (h : v463352 s s') : f s = f s' := by
  obtain ⟨e', g', h'⟩ := h.symm
  obtain ⟨e, g, h⟩ := h
  exact (h.le hf hs hs').antisymm (h'.le hf hs' hs)

variable (I E) in
structure w856221 : Type 1 where
  {ρ : Type}
  {κ : Type}
  [w583114 : Fintype ρ]
  [w488676 : DecidableEq ρ]
  [w354013 : Fintype κ]
  {s : w911996 w656522 ρ κ}
  valid : s.v225906 (v349236 I E)

attribute [instance] w856221.w583114 w856221.w488676 w856221.w354013

instance : Setoid (w856221 I E) := ⟨fun a b => v463352 a.s b.s, fun a => v463352.v419109 a.s, v463352.symm, v463352.trans⟩

variable (I E) in
def w263970 : Type 1 := Quotient (inferInstance : Setoid (w856221 I E))

def v500975 [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : w911996 w656522 ρ κ} (hs : s.v225906
    (v349236 I E)) : w263970 I E :=
  Quotient.mk _ ⟨hs⟩

@[elab_as_elim]
theorem w263970.v777704 {p : w263970 I E → Prop} (a : w263970 I E) (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ]
    {s : w911996 w656522 ρ κ} (hs : s.v225906 (v349236 I E)), p (v500975 hs)) : p a := by
  exact Quotient.inductionOn a fun b => h b.valid

instance : Add (w263970 I E) :=
  ⟨Quotient.map₂ (fun a b => ⟨w772941 a.valid b.valid⟩) fun _ _ h _ _ h' => v463352.v078602 h h'⟩

instance : Zero (w263970 I E) := ⟨v500975 w379920⟩

theorem w019671 [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {s : w911996 w656522 ρ κ}
    {s' : w911996 w656522 ρ' κ'} (hs : s.v225906 (v349236 I E)) (hs' : s'.v225906 (v349236 I E)) :
    v500975 hs + v500975 hs' = v500975 (w772941 hs hs') := rfl

theorem w263970.v329268 (a b c : w263970 I E) : a + b + c = a + (b + c) := by
  exact Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (w736923 x.s y.s z.s)

theorem w263970.v918466 (a b : w263970 I E) : a + b = b + a := by
  exact Quotient.inductionOn₂ a b fun x y => Quotient.sound (w401538 x.s y.s)

theorem w263970.v383019 (a : w263970 I E) : 0 + a = a := by
  exact Quotient.inductionOn a fun x => Quotient.sound (w100255 x.s)

instance : AddCommMonoid (w263970 I E) where
  add_assoc := w263970.v329268
  zero_add := w263970.v383019
  add_zero a := (w263970.v918466 a 0).trans (w263970.v383019 a)
  add_comm := w263970.v918466
  nsmul := nsmulRec

def w511759 (f : w473935 w656522) (a : w263970 I E) : ℝ := f (Quotient.out a).s

theorem w287319 [Fintype ρ] [DecidableEq ρ] [Fintype κ] {f : w473935 w656522} (hf : w676393 I E f)
    {s : w911996 w656522 ρ κ}
    (hs : s.v225906 (v349236 I E)) : w511759 f (v500975 hs) = f s := by
  exact v463352.eq hf (Quotient.out (v500975 hs)).valid hs
    (Quotient.mk_out (s := inferInstance) (⟨hs⟩ : w856221 I E))

def w188526 (Δ : w263970 I E → ℝ) : w473935 w656522 := fun {ρ κ} s =>
  Δ (@Classical.epsilon _ ⟨0⟩ fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ)
    (hs : s.v225906 (v349236 I E)), a = v500975 hs)

theorem w074346 [Fintype ρ] [DecidableEq ρ] [Fintype κ] (Δ : w263970 I E → ℝ) {s : w911996 w656522 ρ κ}
    (hs : s.v225906 (v349236 I E)) : w188526 Δ s = Δ (v500975 hs) := by
  obtain ⟨_, _, _, hs', h⟩ := Classical.epsilon_spec (⟨v500975 hs, _, _, _, hs, rfl⟩ : ∃ a : w263970 I E,
    ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ) (hs : s.v225906 (v349236 I E)), a = v500975 hs)
  exact congrArg Δ (h.trans (Quotient.sound (v463352.v419109 s)))

end w357961.v174784.w826812
