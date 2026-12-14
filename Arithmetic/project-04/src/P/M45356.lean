import P.M89480
import P.M95360
import P.M11388
set_option autoImplicit false
namespace w803620.w185027
theorem den (w676138 : w803620.w846000) : w803620.w277387 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ fr σ ι _ _ _ z D x m c g fg w357546 w113447
  have t := w830396 j w357546.tb fr.2
  obtain ⟨D₀, d0, -⟩ := (w676138 k K fg σ z t).1
  refine v537254 j t fg w357546.tb w357546.fg fr.1 g fun O o a b w374330 => ?_
  obtain ⟨u, hu, e⟩ := w113447 O ⟨o, a⟩
  have h1 : ht (j ∘ x) O ≤ 1 := max_le le_rfl (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (b (x i)))
  have h2 : O.valuation (w740347.w196953.J.w707046 D u) ≤ 1 := w293545 O _ fun p q => w374330 (D p) (fun y => ⟨_, (w803620.w013702.v387518 j t d0.dual w357546.dual p y).symm⟩) _ (hu q)
  exact (O.valuation_le_one_iff _).1 (e.trans (mul_le_one' (pow_le_one' h1 c) (pow_le_one' h2 m)))
end w803620.w185027
