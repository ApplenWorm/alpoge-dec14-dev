module
public import P.M52362
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section
namespace w439130.w843312
open w387988.w897473 (w030724)
open scoped TensorProduct

def w921352 : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  w030724 k K → IsDomain (L ⊗[k] K)

def w954160 : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  w030724 k K → ∀ [IsDomain (L ⊗[k] K)], w030724 L (FractionRing (L ⊗[k] K))

def w942564 : Prop := ∀ (k K L : Type) [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  [IsDomain (L ⊗[k] K)] (D₁ : Derivation k L L) (D₂ : Derivation k K K),
    ∃ D : Derivation k (FractionRing (L ⊗[k] K)) (FractionRing (L ⊗[k] K)),
      (∀ c : L, D (algebraMap (L ⊗[k] K) _ (c ⊗ₜ 1)) = algebraMap (L ⊗[k] K) _ (D₁ c ⊗ₜ 1)) ∧
      ∀ f : K, D (algebraMap (L ⊗[k] K) _ (1 ⊗ₜ f)) = algebraMap (L ⊗[k] K) _ (1 ⊗ₜ D₂ f)

end w439130.w843312
