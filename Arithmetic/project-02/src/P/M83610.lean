import P.M69772
noncomputable section
namespace w439130.w618655.w054604
open w439130.w618655 MvPolynomial
open scoped Classical

variable (w384032 : V.w618655.w450958) (D : w081967) {Γ : w289150}
include w384032 D

theorem w005830 {m : Γ.P → ℤ} (hm : w733139 m) : w537421 Γ fun π _ => (m π : ℂ) := w201411 w384032 D hm

theorem w717440 {n : Γ.P → ℕ} (hn : w733139 n) : w537421 Γ fun π _ => (n π : ℂ) :=
  (w201411 w384032 D (m := fun π => (n π : ℤ)) hn.w163916).congr fun _ _ => (Int.cast_natCast _).symm

theorem w231796 : w537421 Γ fun _ _ => (0 : ℂ) :=
  (w201411 w384032 D (m := fun _ => (0 : ℤ)) (.const _)).congr fun _ _ => Int.cast_zero.symm

theorem w010890 : w537421 Γ fun _ _ => (1 : ℂ) :=
  (w201411 w384032 D (m := fun _ => (1 : ℤ)) (.const _)).congr fun _ _ => Int.cast_one.symm

theorem w394050 {φ ψ : ∀ π, Γ.X π → ℂ} (h : w537421 Γ φ) (h' : w537421 Γ ψ) (f : MvPolynomial (Unit ⊕ Unit) ℤ) :
    w537421 Γ fun π x => aeval (Sum.elim (fun _ => φ π x) fun _ => ψ π x) f :=
  w053247 w384032 D (W := fun _ => Unit ⊕ Unit) (fun _ => f) (.const _) (w233480 (w640446 h) (w640446 h'))

theorem w156571 {φ ψ : ∀ π, Γ.X π → ℂ} (h : w537421 Γ φ) (h' : w537421 Γ ψ) : w537421 Γ fun π x => φ π x + ψ π x :=
  (w394050 w384032 D h h' (X (.inl ()) + X (.inr ()))).congr fun _ _ => by simp

theorem w642585 {φ ψ : ∀ π, Γ.X π → ℂ} (h : w537421 Γ φ) (h' : w537421 Γ ψ) : w537421 Γ fun π x => φ π x - ψ π x :=
  (w394050 w384032 D h h' (X (.inl ()) - X (.inr ()))).congr fun _ _ => by simp

theorem w342590 {φ ψ : ∀ π, Γ.X π → ℂ} (h : w537421 Γ φ) (h' : w537421 Γ ψ) : w537421 Γ fun π x => φ π x * ψ π x :=
  (w394050 w384032 D h h' (X (.inl ()) * X (.inr ()))).congr fun _ _ => by simp

theorem w791226 {φ : ∀ π, Γ.X π → ℂ} (h : w537421 Γ φ) : w537421 Γ fun π x => -φ π x :=
  (w394050 w384032 D h h (-X (.inl ()))).congr fun _ _ => by simp

theorem w800674 {φ : ∀ π, Γ.X π → ℂ} {n : Γ.P → ℕ} (h : w537421 Γ φ) (hn : w733139 n) : w537421 Γ fun π x => φ π x ^ n π :=
  (w053247 w384032 D (W := fun _ => Unit) (fun π => X () ^ n π)
    (w719496 (g := fun π => n π * 1) (hn.mul (.const 1)) fun π => w774988 w384032 (w034423 w384032 _) _) (w640446 h)).congr
    fun _ _ => by simp

omit w384032 D in
theorem v232864 (a φ : ℂ) : a = φ⁻¹ ↔ a * φ = 1 ∨ (φ = 0 ∧ a = 0) := by
  rcases eq_or_ne φ 0 with h | h
  · simp [h]
  · rw [mul_eq_one_iff_eq_inv₀ h]
    simp [h]

theorem w906650 {φ : ∀ π, Γ.X π → ℂ} (h : w537421 Γ φ) : w537421 Γ fun π x => (φ π x)⁻¹ :=
  w664662 D fun _ ρ _ ha => (D.or (w465096 D (w342590 w384032 D ha (h.pull ρ)) (w010890 w384032 D))
    (D.and (w465096 D (h.pull ρ) (w231796 w384032 D)) (w465096 D ha (w231796 w384032 D)))).congr fun _ _ => v232864 _ _

theorem w211889 {φ ψ : ∀ π, Γ.X π → ℂ} (h : w537421 Γ φ) (h' : w537421 Γ ψ) : w537421 Γ fun π x => φ π x / ψ π x :=
  (w342590 w384032 D h (w906650 w384032 D h')).congr fun _ _ => div_eq_mul_inv _ _

omit w384032 in
theorem w048566 {R : ∀ π, Γ.X π → Prop} {φ ψ : ∀ π, Γ.X π → ℂ} [∀ π x, Decidable (R π x)] (hR : v282432 Γ R)
    (h : w537421 Γ φ) (h' : w537421 Γ ψ) : w537421 Γ fun π x => if R π x then φ π x else ψ π x :=
  w664662 D fun _ ρ _ ha => (D.or (D.and (hR.pull ρ) (w465096 D ha (h.pull ρ)))
    (D.and (D.not (hR.pull ρ)) (w465096 D ha (h'.pull ρ)))).congr fun π x => by
      by_cases hc : R (ρ.par π) (ρ.pt x) <;> simp [hc]

end w439130.w618655.w054604
