import P.M33989
import P.M82018

set_option autoImplicit false
namespace w258468.w935823.W
open IntermediateField Set

theorem w231040 (eta : w803620.w584885) (w589699 : w258468.w736967) : w258468.W.w364452 := by
  classical
  rintro k K _ _ _ _ n s z θ T ⟨-, hz, top, hs, hT, w744651, h⟩
  have top' : adjoin (adjoin k (range z)) {θ} = ⊤ := restrictScalars_injective k (by
    rw [adjoin_adjoin_left, union_singleton, top]
    rfl)
  have : FiniteDimensional (adjoin k (range z)) K := by
    have := adjoin.finiteDimensional (hz.isAlgebraic_field.isAlgebraic θ).isIntegral
    rw [top'] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  refine v044035 w589699 hz.1 hs eta top' T hT w744651 fun τ m => ?_
  obtain ⟨φ, w425015, q⟩ := h τ (by simpa only [Finset.mem_insert] using m)
  refine ⟨φ, w425015, fun O o => (le_mul_of_one_le_right' (w803620.w017923 _ O)).trans (q O o), fun O o => le_trans ?_ (q O o)⟩
  rw [map_mul]
  exact mul_le_mul' le_rfl (w803620.w647261 ![τ] O 0)
end w258468.w935823.W
