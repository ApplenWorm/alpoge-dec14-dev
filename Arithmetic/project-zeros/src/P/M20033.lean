module

public import P.M64843
public import P.M53651

@[expose] public section

namespace w920300.w842245

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem w512227 (h : w165825) [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    ∃ f : ℂ → ℂ, w064071 (w682963 ρ) (Module.finrank ℂ ρ.invariants) f := by
  obtain ⟨hex, w264725⟩ := h K L V ρ
  choose P hP using hex
  obtain ⟨f, hfd, w728137⟩ := w264725 P hP
  exact ⟨f, w998290 ρ P hP f hfd w728137⟩

end

end w920300.w842245
