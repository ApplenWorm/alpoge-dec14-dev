module
public import P.M33943
public import P.M91076
public import P.M29110
public import P.M14974
public import P.M25480

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w587673
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

theorem w894633 (E : w131897 → ZMod (p ^ n)) : v040221 p n ∘ E = E := by
  funext ω
  simp [v040221]

theorem v050344.w195616 {E : w131897 → ZMod (p ^ n)} (ha : w849085 n a) (hE : w369767 E) : v050344 E (w255659 S n a E) := by
  have h := (w761562 S ha le_rfl hE).1
  rwa [w894633] at h

theorem w830785 (E₁ E₂ : w131897 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    w704569 (w339665 E₁ E₂ v) (v908891 E₁ E₂) := by
  intro ω ω' h
  simp only [v908891, Prod.mk.injEq] at h
  cases v with
  | infty => simp [w339665, h.2]
  | coe s => simp [w339665, h.1, h.2]

theorem w653886 (E₁ E₂ : w131897 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    w704569 (w734374 (p := p) E₁ E₂ v) (v908891 E₁ E₂) := by
  intro ω ω' h
  simp only [v908891, Prod.mk.injEq] at h
  cases v with
  | infty => simp [w734374, h.1]
  | coe s => simp [w734374, h.2]

theorem v050344.w424058 (ha : w849085 n a) (hc : w849085 n c) {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂))
    (v : OnePoint (ZMod p)) : v050344 (v908891 E₁ E₂) (w372404 S n a c E₁ E₂ v) := by
  have hl := (w418397 (p := p) hE v).1
  exact w849039.w005887 ((v050344.w195616 S ha hl.v206528).mono (w830785 E₁ E₂ v))
    ((v050344.w195616 S hc hl.snd).mono (w653886 E₁ E₂ v))

end w883580.Cone.w587673
