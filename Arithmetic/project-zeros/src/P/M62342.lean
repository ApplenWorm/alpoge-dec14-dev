module

public import P.M58662

@[expose] public section

namespace w920300

open NumberField IsDedekindDomain

noncomputable section

def w740790 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
    ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2

def w986402 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ),
    (∀ v, w969198 ρ v (P v)) →
    ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ (∃ s, g s ≠ 0) ∧
      (∀ s : ℂ, g s = 0 → s.re = 1 / 2) ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (f s / (g s * (s - 1) ^ Module.finrank ℂ ρ.invariants))) ∧
      (Module.finrank ℂ V = 1 → ∀ s, g s = 1)

def w934547 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ),
    (∀ v, w969198 ρ v (P v)) →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)

end

end w920300
