import P.M86899
import P.M95360
import P.M96264
set_option autoImplicit false

open MvPolynomial w740347.w196953.J

namespace w258468.w734342

theorem up (w499272 : w258468.w764964) (w676138 : w803620.w846000) : w258468.w335341 := by
  rintro k F L _ _ _ _ _ _ _ _ K _ _ j cl ⟨hj, w627172⟩ σ _ _ u m f ⟨η, q, χ, A, B, i, D, top, w357546, ir, e1, e2, w694113, w033666, w574061, w727708⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have top' := w072136.top (F := F) j η top hj
  obtain ⟨D', w605472, -⟩ := (w676138 F L (IntermediateField.fg_def.2 ⟨_, Set.finite_range (j ∘ η), top'⟩) σ (j ∘ η ∘ some)
    (w803620.w013702.v042171 hj w627172 w357546.tb)).1
  have J : w707046 D' (j ∘ u) = j (w707046 D u) := by
    rw [w707046, w707046, AlgHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun a b => w803620.w013702.v387518 j w357546.tb w357546.dual w605472.dual a (u b))
  have ev := w072136.ev (F := F) j η q
  refine ⟨j ∘ η, algebraMap k F ∘ q, map (algebraMap k F) χ, map (algebraMap k F) A, map (algebraMap k F) B, i, D', top', w605472,
    ((w499272 k F (Option σ)).1 cl χ).2 ir, by rw [(ev χ).1, e1, map_zero], by rw [(ev χ).2, e2, map_zero], ?_, ?_, ?_, ?_⟩
  · rw [pderiv_map, (ev _).2]
    exact (_root_.map_ne_zero _).2 w694113
  · rw [(ev _).2]
    exact (_root_.map_ne_zero _).2 w033666
  · rw [Function.comp_apply, w574061, map_zero]
  · rw [(ev _).1, (ev _).1, w727708, J, map_mul, map_mul, map_mul, map_pow, Function.comp_apply]

end w258468.w734342
