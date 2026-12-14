import P.M20782
import P.M10104

set_option autoImplicit false

open MvPolynomial

namespace w675311

theorem w158227 : ∀ a b, w321121 a b → w523715 a b := by
  intro a b h N n d K _ _ S
  obtain ⟨c, h⟩ := h N n d (Module.finrank ℚ K)
  have hf : {f : MvPolynomial (Fin N) K | f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤
      c * (1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(NumberField.discr K : ℝ)|)}.Finite :=
    w341306.w891328.fin (w341306.w891328.w831843 _)
  refine ⟨(hf.finite_subsets.image fun G => v609327 (Ideal.span G)).toFinset, fun I hI hl hg => ?_⟩
  obtain ⟨g, G, h1, h2⟩ := h K rfl S I hI hl hg
  refine ⟨g, (Set.Finite.mem_toFinset _).2 ⟨G, h2, ?_⟩⟩
  ext f
  exact (h1 f).symm

end w675311
