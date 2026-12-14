import Mathlib

namespace v648205

open NumberField NumberField.InfinitePlace Complex

def w001138 : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 →
    χ.LFunction s = 0 → s.re = 1 / 2

def w740790 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
    ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2

noncomputable def w527396 (x : ℝ) : ℂ := if 0 < x then 1 else -1

structure w043154 (K : Type*) [Field K] [NumberField K] where
  toFun : Ideal (𝓞 K) → ℂ
  modulus : Ideal (𝓞 K)
  w340140 : Finset {v : InfinitePlace K // v.IsReal}
  w980209 : modulus ≠ ⊥
  map_top : toFun ⊤ = 1
  map_mul : ∀ I J : Ideal (𝓞 K), toFun (I * J) = toFun I * toFun J
  norm_le_one : ∀ I : Ideal (𝓞 K), ‖toFun I‖ ≤ 1
  eq_zero_iff : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → (toFun I = 0 ↔ ¬ IsCoprime I modulus)
  map_span : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ modulus →
    toFun (Ideal.span {a}) = ∏ v ∈ w340140, w527396 (embedding_of_isReal v.2 (a : K))

namespace w043154

variable {K : Type*} [Field K] [NumberField K]

def v137734 (c : w043154 K) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I = 1

noncomputable def coeff (c : w043154 K) (n : ℕ) : ℂ :=
  ∑ᶠ (I : Ideal (𝓞 K)) (_ : Ideal.absNorm I = n), c.toFun I

noncomputable def w040367 (c : w043154 K) (s : ℂ) : ℂ :=
  LSeries c.coeff s

noncomputable def v368909 (c : w043154 K) (s : ℂ) : ℂ :=
  Gammaℝ s ^ (nrRealPlaces K - c.w340140.card) * Gammaℝ (s + 1) ^ c.w340140.card *
    Gammaℂ s ^ nrComplexPlaces K

end w043154

def w632576 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : w043154 K),
    (∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
      (∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.v368909 s * c.w040367 s) ∧
      (¬ c.v137734 → ξ 1 = 0 ∧ ξ 0 = 0)) ∧
    (∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.w040367 s) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B)

def w230043 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ (1 - s) = ξ s) ∧
    ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s

def w784830 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : w043154 K) (ξ : ℂ → ℂ), Differentiable ℂ ξ →
    (∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.v368909 s * c.w040367 s) →
    ∃ C : ℝ, ∀ s : ℂ, ‖ξ s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))

open scoped Classical in
def w590000 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ), ∃ c : w043154 K,
    (∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal] (σ : Gal(L/K)), IsArithFrobAt (𝓞 K) σ Q →
      c.toFun (Q.under (𝓞 K)) =
        if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then (ψ σ : ℂ) else 0) ∧
    ∀ (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K)),
      φ.comp (algebraMap K L) = v.1.embedding → ComplexEmbedding.IsConj φ τ →
      (v ∈ c.w340140 ↔ ψ τ ≠ 1)

structure v724991 : Prop where
  w169491 : w001138
  w535623 : w740790
  w797686 : w230043
  w548916 : w632576
  order : w784830
  w050258 : w590000

end v648205
