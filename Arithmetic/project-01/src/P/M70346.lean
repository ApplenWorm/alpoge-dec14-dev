module
public import Mathlib

@[expose] public section

namespace w439130.w611278.v276569

open TensorProduct

def w140266 : Prop :=
  ∀ (D R : Type) [CommRing D] [IsDomain D] [CommRing R] [Algebra D R] [Algebra.FiniteType D R],
    ∃ a : D, a ≠ 0 ∧ Module.Flat D (Localization.Away (algebraMap D R a))

def w761450 : Prop :=
  ∀ (D R : Type) [CommRing D] [IsDomain D] [CommRing R] [Algebra D R] [Algebra.FiniteType D R]
    (g : R), g ∈ nonZeroDivisors R → ∃ a : D, a ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra D F],
      IsUnit (algebraMap D F a) → (1 : F) ⊗ₜ[D] g ∈ nonZeroDivisors (F ⊗[D] R)

def w243313 : Prop :=
  ∀ (D R : Type) [CommRing D] [IsDomain D] [CommRing R] [Algebra D R] [Algebra.FiniteType D R]
    (w398963 : List R), RingTheory.Sequence.IsWeaklyRegular R w398963 →
    ∃ a : D, a ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra D F], IsUnit (algebraMap D F a) →
      RingTheory.Sequence.IsWeaklyRegular (F ⊗[D] R) (w398963.map fun r => (1 : F) ⊗ₜ[D] r)

def w441213 : Prop :=
  ∀ (D K A : Type) [CommRing D] [IsDomain D] [IsNoetherianRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] [CommRing A] [Algebra D A] [Algebra.FiniteType D A]
    [Module.IsTorsionFree D A] (a b : A),
    IsSMulRegular (K ⊗[D] A) ((1 : K) ⊗ₜ[D] a) → IsSMulRegular (K ⊗[D] A) ((1 : K) ⊗ₜ[D] b) →
    IsSMulRegular ((K ⊗[D] A) ⧸ Ideal.span {(1 : K) ⊗ₜ[D] a}) ((1 : K) ⊗ₜ[D] b) →
    ∃ f : D, f ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra D F], IsUnit (algebraMap D F f) →
      IsSMulRegular (F ⊗[D] A) ((1 : F) ⊗ₜ[D] a) ∧ IsSMulRegular (F ⊗[D] A) ((1 : F) ⊗ₜ[D] b) ∧
        IsSMulRegular ((F ⊗[D] A) ⧸ Ideal.span {(1 : F) ⊗ₜ[D] a}) ((1 : F) ⊗ₜ[D] b)

def w177872 : Prop :=
  w140266 → w761450 → w243313 → w441213

def w757383 : Prop :=
  ∀ (D K A : Type) [CommRing D] [IsDomain D] [IsNoetherianRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] [CommRing A] [Algebra D A] [Algebra.FiniteType D A]
    [Module.IsTorsionFree D A] (a b : A),
    IsSMulRegular (K ⊗[D] A) ((1 : K) ⊗ₜ[D] a) → IsSMulRegular (K ⊗[D] A) ((1 : K) ⊗ₜ[D] b) →
    IsSMulRegular ((K ⊗[D] A) ⧸ Ideal.span {(1 : K) ⊗ₜ[D] a}) ((1 : K) ⊗ₜ[D] b) →
    ∃ f : D, f ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra D F], IsUnit (algebraMap D F f) →
      ∀ z : Localization.Away ((1 : F) ⊗ₜ[D] a * (1 : F) ⊗ₜ[D] b),
        (∃ (u : F ⊗[D] A) (m : ℕ),
          z * algebraMap (F ⊗[D] A) _ (((1 : F) ⊗ₜ[D] a) ^ m) = algebraMap (F ⊗[D] A) _ u) →
        (∃ (v : F ⊗[D] A) (n : ℕ),
          z * algebraMap (F ⊗[D] A) _ (((1 : F) ⊗ₜ[D] b) ^ n) = algebraMap (F ⊗[D] A) _ v) →
        ∃ t : F ⊗[D] A, z = algebraMap (F ⊗[D] A) _ t

end w439130.w611278.v276569
