import P.M54323
import P.M86607
import P.M58312
import P.M69771
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w438664.T
open Matrix w581521.w380013 w581521.w380013.w559729 w990750 K A MvPowerSeries
open w933418 (w940399 v159054 v083616 w289150)
open w692049 (v080436 w042895 w277309)
variable {D : w063846} {C : D.v410370} {p d M M' B : ℕ} [Fact p.Prime] {e : w579524 D C p} {P Q Q' : w300491 e} {y y' : w295602 D.n ℝ} {F F' : w387038 e}
  {a a' k k' : w427199 D.n (w119390 p)} {α : w427199 D.n ℚ} {c c' : w289150 e.w C e.s 3} {x x' : c.R →+* e.w.V} {g h h' κ : w427199 e.s.N ℂ}
  {j Y : w427199 e.s.N e.w.V} {Z : w295602 e.s.N e.w.V} {z : w295602 e.s.N ℂ}
section
variable (h3 : 3 < p)
include h3
end
namespace w457959
variable (E : w457959 e)
include E
end w457959
variable (ty : w372996) (nat : w123242) (w656176 : w186554) (fb : w010274) (w109143 : w476069.w271660) (w644784 : w460388) (red : w380013.w450873) (lx : w314186)
include ty nat w656176 fb w109143 w644784 red lx
theorem w732965 : w786381 (w185926 := (w399838.Y.v836415 14)) (Sₜ := w399838.Y.w632472.top) fun e _ => w457959 e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := w138531 ty nat w656176 fb w109143 w644784 red D C g s
  obtain ⟨c2, -, h2⟩ := w039681 ty nat w656176 fb w109143 w644784 red D C g s
  exact ⟨c1 + c2, by omega, fun p _ e q l => ⟨h1 p e q (by omega), lx, fun n =>
    ((h2 p e q (by omega)).1 _ _ n).imp_right fun a => a.2.2.2⟩⟩
theorem w107178 (w432474 : w195365) : w305597 := fun D C g s => (w732965 ty nat w656176 fb w109143 w644784 red lx D C g s).v817128 fun _ h => ⟨h.1,
  fun p _ e q l _ _ _ _ _ _ _ _ L u _ _ co _ _ => (h.2 p e q l).w488423 w432474 L u co⟩
theorem w676430 : w273784 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := w732965 ty nat w656176 fb w109143 w644784 red lx D C g s
  obtain ⟨c2, -, h2⟩ := red D C g s
  refine ⟨c1 + c2, by omega, fun p _ e q l => ?_⟩
  have E := h1 p e q (by omega)
  refine ⟨fun P o => ?_, fun M k P y F L r => ⟨fun _ _ => w976964 E.v371353 L r, fun Q s _ => w178100 E.v371353 L r s,
    fun _ _ _ _ _ => w648059 E.v371353 L.2.1 r⟩, fun P h w384715 => ?_⟩
  · obtain ⟨P', -, u, -, m, -⟩ := ((h2 p e q (by omega)).1 P o).1
    exact ⟨P'.a, P'.y, P'.E, fun M => ⟨m, 1, w932978, by rwa [one_mul]⟩⟩
  obtain ⟨i, c, x, j, a, f, u⟩ := id w384715
  have a : w231902 e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  refine ⟨fun M k y F ⟨_, _, _, w⟩ => (w012341 lx (w400288 u w) (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i))
    (w179757 a _).1).2 (w384863 f _), fun z s => ?_⟩
  obtain ⟨Z, rfl, t⟩ := w354424 s
  rw [pow_one]
  have t := w777485 t p
  obtain ⟨x', Y, -, y, -, f'⟩ := o097893 (E.K ⊤) (v014755 u.1) E.w165243 x (w939312 (w321692 E.w113447 (w089824 t) fun _ _ => trivial) a) (w415937 f)
  exact ⟨(E.mk' t i a f u y f').1, fun Q s => ⟨E.w384715 t w384715 s, fun _ => E.v584265 t w384715 s⟩⟩
end w581521.w438664.T
