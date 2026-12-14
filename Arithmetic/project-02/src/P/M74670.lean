import P.M31453

noncomputable section
namespace w439130.v240138.w327514
open w563048.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem v282529 {D : w385141 k F} {P : v921748 k F} {x : F} (hx : x ∈ w169090 D) :
    x ∉ w169090 (D - v749107 P) ↔ P.1 x = WithZero.exp (D P) := ⟨w893083 hx, w322116⟩

theorem w077304 {P : v921748 k F} {x : F} {n : ℤ} (h : P.1 x = WithZero.exp n) : P.v121985 x = -n := w345134 h

theorem w341990 {P : v921748 k F} {x : F} {n : ℤ} (h : P.1 x = WithZero.exp n) : x ≠ 0 := by
  rintro rfl; simp only [map_zero] at h; exact WithZero.exp_ne_zero h.symm

theorem w620740 {P : v921748 k F} {x y : F} (x0 : x ≠ 0) (w253539 : y ≠ 0) : P.v121985 (y / x) = P.v121985 y - P.v121985 x := by
  rw [div_eq_mul_inv, P.v232594 w253539 (inv_ne_zero x0), show x⁻¹ = x ^ (-1 : ℤ) by simp, P.w674486]; ring

variable [IsAlgClosed k] [w523590 k F]

theorem w246360 {D : w385141 k F} {x y : F} (hx : x ∈ w169090 D) (hy : y ∈ w169090 D) (x0 : x ≠ 0) (w253539 : y ≠ 0)
    (h : ∀ P, P.1 x = WithZero.exp (D P) ∨ P.1 y = WithZero.exp (D P)) :
    (w269440 k (y / x))⁻ = w269440 k x + D := by
  ext P
  have ex := (w904456 x0).1 hx P
  have w445233 := (w904456 w253539).1 hy P
  have e : P.v121985 (y / x) = P.v121985 y - P.v121985 x := by
    rw [div_eq_mul_inv, P.v232594 w253539 (inv_ne_zero x0), show x⁻¹ = x ^ (-1 : ℤ) by simp, P.w674486]; ring
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.add_apply, w042603, w042603, e,
    Finsupp.zero_apply]
  rcases h P with h | h
  · rw [w077304 h]; omega
  · rw [w077304 h]; omega

end w439130.v240138.w327514
