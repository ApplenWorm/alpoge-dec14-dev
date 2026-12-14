module
public import Mathlib

@[expose] public section

namespace w439130.w611278.v276569

def w299601 : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (a : A), a ≠ 0 →
    IsLocalRing.maximalIdeal A ∈ associatedPrimes A (A ⧸ Ideal.span {a}) →
    (IsLocalRing.maximalIdeal A).IsPrincipal

def w019914 : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (a : A) (P : Ideal A), a ≠ 0 → P ∈ associatedPrimes A (A ⧸ Ideal.span {a}) → P.height = 1

def w200825 : Prop :=
  w299601 → w019914

def w036881 : Prop :=
  ∀ (k A M : Type) [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] (V : Submodule k A),
    (∀ P ∈ associatedPrimes A M, ¬ (V : Set A) ⊆ P) →
    ∃ F : Finset (Submodule k A), (∀ U ∈ F, ¬ V ≤ U) ∧
      ∀ c ∈ V, (∀ U ∈ F, c ∉ U) → IsSMulRegular M c

def w739634 : Prop :=
  ∀ (k E : Type) [Field k] [Infinite k] [AddCommGroup E] [Module k E] (V : Submodule k E)
    (F : Finset (Submodule k E)), V ≠ ⊥ → (∀ U ∈ F, ¬ V ≤ U) →
    ∃ c ∈ V, c ≠ 0 ∧ ∀ U ∈ F, c ∉ U

def w338484 : Prop :=
  ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [IsDomain A] [Algebra k A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] {σ : Type} (χ : σ → A),
    (∀ P : Ideal A, P.IsPrime → Ideal.span (Set.range χ) ≤ P → 2 ≤ P.height) →
    ∀ w108214 ∈ Submodule.span k (Set.range χ), w108214 ≠ 0 →
    ∃ F : Finset (Submodule k A), (∀ U ∈ F, ¬ Submodule.span k (Set.range χ) ≤ U) ∧
      (∀ w065764 ∈ Submodule.span k (Set.range χ), (∀ U ∈ F, w065764 ∉ U) →
        IsSMulRegular (A ⧸ Ideal.span {w108214}) w065764) ∧
      ∃ w065764 ∈ Submodule.span k (Set.range χ), w065764 ≠ 0 ∧ IsSMulRegular (A ⧸ Ideal.span {w108214}) w065764

def w114641 : Prop :=
  ∀ (A : Type) [CommRing A] (a b : A), IsSMulRegular A a →
    IsSMulRegular (A ⧸ Ideal.span {a}) b →
    ∀ (m n : ℕ) (u v : A), b ^ n * u = a ^ m * v → ∃ t, u = a ^ m * t ∧ v = b ^ n * t

def w670605 : Prop :=
  ∀ (A : Type) [CommRing A] (a b : A), IsSMulRegular A a → IsSMulRegular A b →
    (∀ (m n : ℕ) (u v : A), b ^ n * u = a ^ m * v → ∃ t, u = a ^ m * t ∧ v = b ^ n * t) →
    ∀ z : Localization.Away (a * b),
      (∃ (u : A) (m : ℕ), z * algebraMap A _ (a ^ m) = algebraMap A _ u) →
      (∃ (v : A) (n : ℕ), z * algebraMap A _ (b ^ n) = algebraMap A _ v) →
      ∃ t : A, z = algebraMap A _ t

def w601825 : Prop :=
  ∀ (A : Type) [CommRing A] (a b : A), IsSMulRegular A a → IsSMulRegular A b →
    IsSMulRegular (A ⧸ Ideal.span {a}) b →
    ∀ z : Localization.Away (a * b),
      (∃ (u : A) (m : ℕ), z * algebraMap A _ (a ^ m) = algebraMap A _ u) →
      (∃ (v : A) (n : ℕ), z * algebraMap A _ (b ^ n) = algebraMap A _ v) →
      ∃ t : A, z = algebraMap A _ t

end w439130.w611278.v276569
