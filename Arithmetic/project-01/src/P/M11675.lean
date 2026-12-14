import P.M99734
import P.M24418
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module w341306 w341306.w618655 w675311.E w675311.B w675311.C w675311.K.v893965

namespace w675311.L

theorem w738454 : w725441 → w409427 := by
  intro o
  obtain ⟨G, w076372, h⟩ := o.maps
  refine ⟨fun σ => G (σ + 1), w076372.comp Computable.succ, ?_⟩
  intro σ N n d K _ _ S hσ I R _ _ x g f
  obtain ⟨gt, T, ξ, a, b, c⟩ := C.w009958.v044035 o g f
  exact C.w009958.w074208.trans (h _ R (σ + 1) N _ ξ (by omega) ⟨T, fun A u => (a A u).trans (by omega), rfl⟩ b c R gt)

end w675311.L
