import P.M74378
import P.M94145
set_option autoImplicit false
noncomputable section
namespace w419881.w974167
open MvPolynomial Filter w957154.A

theorem w102498 (w835748 : w261321) (dom : w390190) (w907786 : w329354) : w419881.w999032 := by
  intro ι _ p Z h zp w512847
  obtain ⟨r, π, v, l, i⟩ := v469795 h
  obtain ⟨B, w858269, hB⟩ := w151909 w835748 dom h i w512847
  obtain ⟨a, e, h1, h2⟩ := w835798 w907786 v
  have z : ∀ x ∈ Z, ∀ g ∈ p, eval x g = 0 := fun x q g o => zp q o
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop a, eventually_ge_atTop e, eventually_ge_atTop B.totalDegree] with b w747348 w583709 w462446 w810668
  refine ⟨r, w747348, a, w583709, ⟨π, B, l, w858269, w810668, hB⟩, fun π' l' => ?_, fun A dA => or_iff_not_imp_left.2 fun n π' l' => ?_⟩
  · obtain ⟨C, C0, w849597, q⟩ := h1 π' l'
    exact ⟨C, C0, w849597, fun x o => (w684590 π' C x).symm.trans (z x o _ q)⟩
  · obtain ⟨C, C0, w849597, Q, q⟩ := h2 A (fun o => n fun x u => z x u A o) dA π' l'
    refine ⟨C, C0, w849597.trans w462446, fun x o => ?_⟩
    have := z x o.1 _ q
    rwa [map_sub, map_mul, o.2, zero_mul, zero_sub, neg_eq_zero, w684590] at this

end w419881.w974167
