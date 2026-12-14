import P.M02876
import P.M22247

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace w675311.W

theorem w042869 : v119115 → w341306.w618655.w087046 → v602443 := by
  intro o _ N n A _ I
  refine ⟨fun d a b h => ⟨⟨h.integral, ?_⟩, w492572.hom h.cut, fun D hD => ⟨w492572.up hD h.cut, h.integral, h.canonical⟩⟩,
    fun h => ⟨fun g => ⟨fun k _ φ => w492572.w563238 o.subst o.move g φ (h.integral k φ), ?_⟩, fun B _ ψ => ⟨fun k _ φ => ?_, ?_⟩,
      fun _ => ?_⟩⟩
  · obtain ⟨e, γ, h1⟩ := h.canonical
    exact w492572.w431415 h1
  · obtain ⟨e, γ, h1, -⟩ := (o.w298628 N n 0 0 A I g).1 0 _ (w492572.w721748 h.smooth)
    exact w492572.w431415 h1
  · rw [w492572.v817012]
    exact h.integral k _
  · exact w492572.w431415 (v191352.w761668 ψ I _ (w492572.w721748 h.smooth))
  · obtain ⟨L, _, ψ, x, hx⟩ := w492572.v779970 (I := I) fun k _ φ => (h.integral k φ).imp fun P hP => ⟨hP.1, hP.2.1⟩
    obtain ⟨w, hw, -⟩ := h.smooth L ψ x hx.1 hx.2
    exact w492572.le hw

end w675311.W
