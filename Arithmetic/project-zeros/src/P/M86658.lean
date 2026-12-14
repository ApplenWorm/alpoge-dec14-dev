import Mathlib
import P.M33870
import P.M96595

namespace v648205

namespace w507089

namespace v900284

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

abbrev w599111 (ψ : Gal(L/K) →* ℂˣ) : IntermediateField K L :=
  IntermediateField.fixedField ψ.ker

def w612681 (ψ : Gal(L/K) →* ℂˣ) : Gal(↥(w599111 ψ)/K) →* ℂˣ :=
  (QuotientGroup.lift ψ.ker ψ le_rfl).comp
    (IsGalois.normalAutEquivQuotient ψ.ker).symm.toMonoidHom

theorem w614903 (ψ : Gal(L/K) →* ℂˣ) (σ : Gal(L/K)) :
    w612681 ψ (AlgEquiv.restrictNormalHom (w599111 ψ) σ) = ψ σ := by
  have h : (IsGalois.normalAutEquivQuotient ψ.ker).symm
      (AlgEquiv.restrictNormalHom (w599111 ψ) σ) = (QuotientGroup.mk σ : Gal(L/K) ⧸ ψ.ker) := by
    rw [MulEquiv.symm_apply_eq, IsGalois.normalAutEquivQuotient_apply]
  simp only [w612681, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h]
  rfl

theorem w145345 (ψ : Gal(L/K) →* ℂˣ) : Function.Injective (w612681 ψ) := by
  have hl : Function.Injective (QuotientGroup.lift ψ.ker ψ le_rfl) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [QuotientGroup.eq_one_iff]
      simpa using hx
  exact hl.comp (MulEquiv.injective _)

end

end v900284

end w507089

end v648205
