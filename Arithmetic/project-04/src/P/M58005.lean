module
public import P.M88093
public import P.M13299
public import P.M22491

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem w865086 (f : Frame W p L) (hj : w420111 W ≠ 0) (hj' : w420111 W ≠ 1728) (hp : 1000 ≤ p)
    (s t : L ≃ₐ[ℚ] L) (a : F →+* L) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ f.S (s * t) a = ε • (f.S s ((t : L →+* L).comp a) * f.S t a) := by
  have hcomp : ((s * t : L ≃ₐ[ℚ] L) : L →+* L).comp a = (s : L →+* L).comp ((t : L →+* L).comp a) :=
    RingHom.ext fun x => rfl
  obtain ⟨hj0, hj1⟩ := w849400 f hj hj' ((s : L →+* L).comp ((t : L →+* L).comp a))
  have w557112 : (f.S s ((t : L →+* L).comp a) * f.S t a).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (w497469 f _ _) (w497469 f _ _)
  refine w923198 (by omega) hj0 hj1 (w497469 f _ _) w557112 fun v _ => ?_
  have h1 := f.w929870 (s * t) a 0 v
  rw [AlgEquiv.mul_apply, f.w929870 t a 0 v, f.w929870 s _ 0, Matrix.mulVec_mulVec, hcomp] at h1
  have h2 := congrArg f.ι h1
  rw [f.w766872, f.w766872] at h2
  exact h2.symm

end w387988.v622112
