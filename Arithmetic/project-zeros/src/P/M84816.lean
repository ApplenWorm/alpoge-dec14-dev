module

public import P.M79029
public import Mathlib.RingTheory.Frobenius
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

@[expose] public section

namespace w920300

open NumberField NumberField.InfinitePlace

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

end w920300
