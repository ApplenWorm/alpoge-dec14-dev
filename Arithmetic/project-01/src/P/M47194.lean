import P.M93984
import P.M72272
import P.M88833
set_option autoImplicit false
namespace w675311.B
open MvPolynomial
theorem w389833 : w639336 → w673136 → w921217 → w785506.w321121 := by
  intro o w281695 w733344 N n d r
  obtain ⟨a, D, w733344⟩ := w733344 N n d r
  obtain ⟨c, w281695⟩ := w281695 N n D a r
  refine ⟨c + c * (3 * (c * (a + 1))), fun K _ _ e S I w113447 => ?_⟩
  obtain ⟨g, t, G, t0, l, s, gt, off⟩ := w733344 K e S I w113447
  obtain ⟨L, R, _, _, _, _, _, x, u, χ, f, w583643, top, n0, z, dg, sz⟩ := w281695 K e _ G (Nat.mul_pos t0 (Finset.prod_pos fun w _ => w387822.v585129 w)) gt off
  have w511031 : w785506.w199692 (v609327 (gen (w910061 (algebraMap K L) G))) x := ⟨w583643.1.2, w583643.2⟩
  rw [((o.gen N K _ G).2.2.2 L _).1, (o.field N K L _).2.1, s, (o.move N K I g).2.2.2.2.2.1] at w511031
  exact ⟨L, R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, u, χ, f.trans (Nat.le_add_right _ _), w811975.v481252 o.move w511031, top, n0, z, dg.trans (Nat.le_add_right _ _),
    fun α => (w387822.v115716 o.w988942 (sz α)).trans (w387822.v952775 S t0 Module.finrank_pos f l)⟩
end w675311.B
