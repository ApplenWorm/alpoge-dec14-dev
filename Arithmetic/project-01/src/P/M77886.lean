import P.M02876
import P.M22247
import P.M36425

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace w675311.W

theorem w185630 : v119115 → w341306.w618655.w087046 → v602443 → w215908 → v468098 := by
  intro o _ _ ld N n d a b K _ _ O I hO hM _ q G hG hr hz
  have := (w759631.v113605 hM).1
  obtain ⟨L, _, ψ, ξ, hξ⟩ := w492572.w630204 I
  exact w759631.v044035 o.sat o.gen o.w891976 hM ψ ξ hξ G hG hr hz fun k _ φ ι κ x hx h0 =>
    ld N _ O k φ (G ∘ ι) κ x (fun j => hx.2 _ (Ideal.subset_span ⟨ι j, rfl⟩)) h0

end w675311.W
