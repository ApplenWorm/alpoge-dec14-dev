module

public import P.M58662
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace w920300

noncomputable section

open NumberField IsDedekindDomain

def w507275 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (s₀ : ℂ), s₀ ≠ 1 →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (τ : Representation ℂ (L ≃ₐ[K] L) W),
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ (L ≃ₐ[K] L) V) (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ),
        (∀ v, w969198 ρ v (P v)) → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        (∀ s : ℂ, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
            (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)) →
        analyticOrderAt f s₀ = Module.finrank ℂ (ρ.linHom τ).invariants) ∧
      ∀ (M : IntermediateField K L) (Z : ℂ → ℂ), Differentiable ℂ Z →
        (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta M s) →
        analyticOrderAt Z s₀ = Module.finrank ℂ
          (Representation.invariants (τ.comp M.fixingSubgroup.subtype))

end

end w920300
