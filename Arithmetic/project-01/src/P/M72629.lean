import P.M45289
import P.M36235

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField

namespace w675311.E

theorem w392500 : v119115 → w990209 → w498183 → w432403 → w623070 := by
  rintro o _ fs ⟨c, hc, h⟩
  refine ⟨c, hc, fun σ s N n d a b K _ _ F h1 h2 h3 H hH hF => ?_⟩
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨D, k, e', G, γ, Z, d0, d1, hN, hG, hg, hα, w512847, w249014, pc⟩ := h σ s N n d a b K F h1 h2 h3 φ H hH hF
  refine ⟨D, d0, d1, fun L _ _ _ O hO => ?_⟩
  obtain ⟨j, ι, hι, e1, e2, w694113⟩ := w376405.ring φ O D hO
  obtain ⟨p1, p2⟩ := fs N n d a b k e' O ℂ _ ι Z (w910061 j G) hι (fun t ht => w694113 t (w512847 t ht)) fun i => (hG i).map j
  rw [w376405.w128421, e1] at p1 p2
  obtain ⟨w042049, γ₀, -, w182631⟩ := p2 γ hN w249014
  exact ⟨w376405.v418731 _ O F D (fun α => (hF α).1) hα hO, gen (w910061 j G), w376405.w770325 o.w553143 O _ _ j e2 G F hg,
    o.w115530 N _ O _ _ w042049 (p1 pc), e', γ₀, w182631⟩

end w675311.E
