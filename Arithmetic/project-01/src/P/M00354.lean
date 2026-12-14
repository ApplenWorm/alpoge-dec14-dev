module
public import P.M70841
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

noncomputable section

universe u

namespace w439130.w611278.v100749

open MvPolynomial TensorProduct w768258

section w253815

variable {B C M : Type*} [CommRing B] [LinearOrder C] [AddCommGroup M] [Module B M]

def w587209 (y : C → Module.End B M) (N : ℕ) (c : Finset C → M) (J : Finset C) : M :=
  ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (y j ^ N) (c (J.erase j))

def w540970 (y : C → Module.End B M) (I : Finset C) : Module.End B M :=
  ((I.sort (· ≤ ·)).map y).prod

def w712523 (y : C → Module.End B M) (ℳ : ℕ → Submodule B M) (q m : ℕ) : Prop :=
  ∀ (N : ℕ) (c : Finset C → M), (∀ I, I.card = q → c I ∈ ℳ (m + q * N)) →
    (∀ J, J.card = q + 1 → ∃ N', (w540970 y J ^ N') (w587209 y N c J) = 0) →
    ∃ (N' : ℕ) (b : Finset C → M), (∀ I, I.card + 1 = q → b I ∈ ℳ (m + I.card * (N + N'))) ∧
      ∀ I, I.card = q → (w540970 y I ^ N') (c I) = w587209 y (N + N') b I

end w253815

def w266051 {C B : Type*} [CommRing B] (𝔞 : Ideal (MvPolynomial C B)) (P : Type*)
    [AddCommGroup P] [Module B P] (c : C) : Module.End B ((MvPolynomial C B ⧸ 𝔞) ⊗[B] P) :=
  (LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))).rTensor P

def w058857 {C B : Type*} [CommRing B] (𝔞 : Ideal (MvPolynomial C B)) (P : Type*)
    [AddCommGroup P] [Module B P] (m : ℕ) : Submodule B ((MvPolynomial C B ⧸ 𝔞) ⊗[B] P) :=
  LinearMap.range (((Ideal.Quotient.mkₐ B 𝔞).toLinearMap ∘ₗ
    (homogeneousSubmodule C B m).subtype).rTensor P)

def w943614 : Prop :=
  ∀ (B C : Type) [CommRing B] [IsNoetherianRing B] [Fintype C] [LinearOrder C]
    (𝔞 : Ideal (MvPolynomial C B)), (∀ G ∈ 𝔞, ∀ m, homogeneousComponent m G ∈ 𝔞) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∃ n₀ : ℕ, ∀ (B' ν : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ ≤ m →
      w712523 (w266051 𝔞 (ν →₀ B')) (w058857 𝔞 (ν →₀ B')) q m

def w885536 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ G ∈ 𝔞, ∀ m, homogeneousComponent m G ∈ 𝔞) →
    ∃ C : w768258 ι B, C.rank 0 = 1 ∧ (∀ k, C.twist 0 k = 0) ∧
      (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) ∧
      ∀ j d₀, C.w219418 j d₀

def w378094 : Prop := w754922.{u} → w885536.{u}

def w895006 : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] (φ : B →+* B') (C : w768258 ι B)
    (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    ∀ v : Fin (C.rank 0) → MvPolynomial ι B',
      (∃ u, ((C.v288993 φ).diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞.map (MvPolynomial.map φ)

def w338050 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : w768258 ι B)
    (𝔞 : Ideal (MvPolynomial ι B)), C.rank 0 = 1 → (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    ∀ q m : ℕ, C.w063404 0 q m →
      w712523 (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c)))
        (fun m => LinearMap.range ((Ideal.Quotient.mkₐ B 𝔞).toLinearMap ∘ₗ
          (homogeneousSubmodule ι B m).subtype)) q m

def w367856 : Prop :=
  ∀ (ι B B' ν : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] [CommRing B'] [Algebra B B']
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ),
    w712523 (fun c => LinearMap.mulLeft B'
        (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (X c)))
      (fun m => LinearMap.range
        ((Ideal.Quotient.mkₐ B' (𝔞.map (MvPolynomial.map (algebraMap B B')))).toLinearMap ∘ₗ
          (homogeneousSubmodule ι B' m).subtype)) q m →
    w712523 (w266051 𝔞 (ν →₀ B')) (w058857 𝔞 (ν →₀ B')) q m

def w973361 : Prop :=
  ∀ (ι B B' ν : Type u) [LinearOrder ι] [IsEmpty ι] [CommRing B] [CommRing B'] [Algebra B B']
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ), 1 ≤ m →
    w712523 (w266051 𝔞 (ν →₀ B')) (w058857 𝔞 (ν →₀ B')) q m

end w439130.w611278.v100749
