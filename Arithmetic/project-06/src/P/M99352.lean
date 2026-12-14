module
public import P.M41261

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v625783
namespace w957166
open Polynomial

variable {L : Type} [Field L]

theorem w615961 (g : L[X]) (a t : L) :
    g.comp (C a + C t * X) = (taylor a g).comp (C t * X) := by
  rw [taylor_apply, comp_assoc]
  congr 1
  simp only [add_comp, X_comp, C_comp]
  ring

theorem w468290 (g : L[X]) (a t : L) (k : ℕ) :
    (g.comp (C a + C t * X)).coeff k = (hasseDeriv k g).eval a * t ^ k := by
  rw [w615961, comp_C_mul_X_coeff, taylor_coeff]

theorem w263770 (g : L[X]) (a t b : L) :
    (derivative (g.comp (C a + C t * X))).eval b = t * (derivative g).eval (a + t * b) := by
  simp [derivative_comp, eval_comp]

theorem w341369 (g : L[X]) (x a : L) :
    (g.comp (C a + C (x - a) * X)).eval 1 = g.eval x := by
  simp [eval_comp]

end w957166

open Polynomial w957166 in
theorem w439981 : w957166 := by
  intro L _ w g x a hx hax w752278
  have ht : x - a ≠ 0 := sub_ne_zero.mpr hax.symm
  have hwt : 0 < w (x - a) := w.pos ht
  refine ⟨by rw [w341369, hx], ?_, ?_, ?_, w468290 g a (x - a)⟩
  · rw [w263770]
    congr 2
    ring
  · intro h
    have := w752278 x h
    rw [sub_self, map_zero] at this
    exact absurd this (not_le.mpr hwt)
  · intro b hb
    rw [w263770] at hb
    have w854758 : (derivative g).eval (a + (x - a) * b) = 0 := (mul_eq_zero.mp hb).resolve_left ht
    have h := w752278 _ w854758
    have hx' : x - (a + (x - a) * b) = (x - a) * (1 - b) := by ring
    rw [hx', map_mul, w.map_sub 1 b] at h
    exact (le_mul_iff_one_le_right hwt).mp (by simpa using h)

end w439130.v262029.w988133.v625783
