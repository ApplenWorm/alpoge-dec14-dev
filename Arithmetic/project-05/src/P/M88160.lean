module
public import P.M69270
import P.M19194

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open MvPolynomial

theorem w413282 {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} {w316707 : Type}
    {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} {deg : w316707 → ℕ}
    (w178376 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (ω : w352902 ρ) (z : Fin (r + 1) → F) (o b : Fin (r + 1)) (w884877 : z o = 1) (hzb : z b ≠ 0)
    (y : Fin (r + 1) → F) (hy : w439130.w408040.v732650 ρ z y) (a : Fin ω.g) :
    ∑ l, aeval z (ω.c a o l) * y l =
      ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * ((y l - z l / z b * y b) / z b) := by
  have hq : (fun j => z j / z b) = fun j => (z b)⁻¹ * z j := funext fun j => div_eq_inv_mul _ _
  have w808970 : w439130.w408040.v732650 ρ z z := by
    refine ⟨hy.1, fun i => ⟨(hy.2 i).1, ?_⟩⟩
    have h := congrArg (aeval z) (w178376 i).sum_X_mul_pderiv
    simpa [map_sum, (hy.2 i).1] using h
  have hsep : ∑ l, aeval z (ω.c a b l) * z l = 0 :=
    (ω.w611696 F z z w808970).2 ⟨1, by simp⟩ a b
  have w066773 := ω.glue F z y hy a b o
  rw [w884877, one_pow, one_mul] at w066773
  have hL : ∑ l, aeval z (ω.c a o l) * y l =
      (∑ l, aeval z (ω.c a b l) * y l) / z b ^ (ω.M + 1) := by
    rw [w066773, mul_div_cancel_left₀ _ (pow_ne_zero _ hzb)]
  have hR : ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * ((y l - z l / z b * y b) / z b) =
      ((z b)⁻¹ ^ ω.M / z b) * ∑ l, aeval z (ω.c a b l) * y l -
        ((z b)⁻¹ ^ ω.M / z b / z b * y b) * ∑ l, aeval z (ω.c a b l) * z l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(ω.homogeneous a b l).v526583]
    ring
  rw [hL, hR, hsep, mul_zero, sub_zero]
  field_simp
  rw [one_div, inv_pow, pow_succ]
  field_simp

end w387988.w607049.w782690
