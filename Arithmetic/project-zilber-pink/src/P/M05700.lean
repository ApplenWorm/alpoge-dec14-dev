import P.M46520
import P.M86607
import P.M32157
import P.M53486
import P.M09041
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix MvPowerSeries
open w692049 (w555103)
variable {n l p m : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A R : Type} [CommRing A] [CommRing R] {a : w151962 n m R}
theorem w745321 (ty : w372996) (fb : w010274) (w656176 : w186554) : w453426 (w185926 := (w399838.Y.v836415 3)) (Sₜ := w399838.Y.w632472.top) fun p _ _ H μ Λ _ => w403676 p H μ Λ := w581521.w380013.w453426.up (
  w673617 ty (w673617 fb (w673617 w656176 (w389899 fun _ _ _ _ _ _ _ hp o E w656176 fb ty => ⟨⟨hp, o⟩, E, fun m R _ a k =>
    ⟨ty m R a k, fb m R a k, fun A _ I π x h => (w656176 m R a k A I π x h).1⟩⟩))))
namespace w403676
variable (W : w403676 p H μ Λ) (o : a.v364617 p H μ Λ)
include W
include o
end w403676
theorem w282347 (ty : w372996) (fb : w010274) (w656176 : w186554) (w603763 : w300258) : w303756 := w581521.w380013.w063171.up ( w673617 (w745321 ty fb w656176) (w389899 fun p _ _ _ _ _ _ hp _ _ W _ _ _ a o
    A _ m' φ₀ φ x₀ G₀ G k₀ w r b wn w456038 c => by
  obtain ⟨s, ⟨f, t⟩, u⟩ := W.move o w.1 w.2.1 (fun a h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (IsReduced.eq_zero _ ⟨p, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩))) b (w215020 wn _) w456038 c
  obtain ⟨z, ⟨f', e1, e2⟩, u'⟩ := W.w055653 o w603763 w wn f
  refine ⟨z, ⟨f'.1, f'.2.1, f'.2.2, e1 ▸ e2 ▸ t⟩, fun y ⟨w223984, y2, w501625, w822701⟩ => ?_⟩
  have := Prod.ext_iff.1 (u (_, _) ⟨w407004 ⟨w223984, y2, w501625⟩ constantCoeff (w037702 w603763 hp w).symm, w822701⟩)
  exact u' y ⟨⟨w223984, y2, w501625⟩, this⟩))
end w581521.w380013.w559729
