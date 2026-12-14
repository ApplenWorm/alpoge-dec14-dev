import Mathlib
import P.M33870

namespace v648205

section Primes

open NumberField IsDedekindDomain Filter Topology

noncomputable section

def w092037 {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) : ℕ :=
  {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.ncard

def w698405 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (σ : Gal(L/K)) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
    Q.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q}

end

end Primes

section Line

open NumberField NumberField.InfinitePlace IsDedekindDomain Filter Topology
open scoped nonZeroDivisors

noncomputable section

open scoped Classical in
def w043154.w124057 {K : Type*} [Field K] [NumberField K] (c : w043154 K) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.v137734 then s - 1 else 1) * c.w040367 s) ∧
    ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

def w753708 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : w043154 K), c.w124057

end

end Line

end v648205
