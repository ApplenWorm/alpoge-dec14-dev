module
public import P.M05225
public import P.M73884
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial

def w675134 : Prop := ∀ (R : Type) [CommRing R] (D : ℕ) (f : PowerSeries R) (P Q : R[X]), Q.coeff 0 = 1 →
  (∀ n < 2 * D, PowerSeries.coeff n ((Q : PowerSeries R) * f) = P.coeff n) →
    let M : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) R := Matrix.of fun r c =>
      (Sum.elim (fun i : Fin D => X ^ (i : ℕ) * Q) (fun i : Fin D => X ^ (i : ℕ) * P) r).coeff
        (Sum.elim (fun j : Fin D => (j : ℕ)) (fun j : Fin D => D + (j : ℕ)) c)
    (Matrix.of fun i j : Fin D => PowerSeries.coeff ((i : ℕ) + j + 1) f).det = M.det ∨
      (Matrix.of fun i j : Fin D => PowerSeries.coeff ((i : ℕ) + j + 1) f).det = -M.det

def w665356 : Prop := ∀ (k k₀ : Type) [Field k] [CharZero k] [Field k₀] [Algebra k k₀] (g : ℕ)
  (D : Fin g → Derivation k k₀ k₀),
    (∀ f h : k₀, v239065 (fun a => D a) (f * h) = v239065 (fun a => D a) f * v239065 (fun a => D a) h) ∧
    (∀ f h : k₀, v239065 (fun a => D a) (f + h) = v239065 (fun a => D a) f + v239065 (fun a => D a) h) ∧
    ∀ c : k, v239065 (fun a => D a) (algebraMap k k₀ c) = PowerSeries.C (MvPolynomial.C (algebraMap k k₀ c))

def w962923 : Prop := ∀ (A : Type) [Field A] [CharZero A] (g : ℕ) (D : Fin g → A → A) (f : A) (m : ℕ),
  MvPolynomial.C ((m : A) + 1) * w578592 D f (m + 1) = ∑ a, MvPolynomial.X a * w578592 D (D a f) m

def w548605 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (g : ℕ) (t : Fin g → L),
  (∀ j, t j ≠ 0) → ∀ j, IsAlgebraic (IntermediateField.adjoin k (Set.range (w363536 t))) (t j)

def w533267 : Prop := ∀ (k K L : Type) [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  (ψ : K →ₐ[k] L) (δ : Derivation k L L) (O : ValuationSubring L), (∀ f ∈ O, O.valuation (δ f) < 1) →
    ∀ s t : K, w317210 k K (O.comap (ψ : K →+* L)) (s • KaehlerDifferential.D k K t) →
      O.valuation (ψ s * δ (ψ t)) < 1

def w087851 : Prop := ∀ (Ω L : Type) [Field Ω] [CharZero Ω] [Field L] [Algebra Ω L]
  [Algebra (RatFunc Ω) L] [IsScalarTower Ω (RatFunc Ω) L] [FiniteDimensional (RatFunc Ω) L] (δ : Derivation Ω L L),
    δ (algebraMap (RatFunc Ω) L RatFunc.X) = 1 → ∀ O : ValuationSubring L, (∀ c : Ω, algebraMap Ω L c ∈ O) →
      O.valuation (algebraMap (RatFunc Ω) L RatFunc.X)⁻¹ < 1 → ∀ f ∈ O, O.valuation (δ f) < 1

def w555947 : Prop :=
  w439130.V.v651840.w089210 → w439130.V.v651840.w995348 → w087851

def w317407 : Prop := ∀ (k : Type) [Field k] (g n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k),
  H₁.IsHomogeneous n → H₂.IsHomogeneous n → (w056944 n v H₁ H₂).IsHomogeneous (n * n)

def w003739 : Prop := ∀ (k : Type) [Field k] (g n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k),
  (∀ c : k, w031826 (w056944 n v H₁ H₂) (c • v)) ∧
    ∀ w : Fin g → k, w031826 H₁ w → w031826 H₂ w →
      w031826 (w056944 n v H₁ H₂) w

def w921410 : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  (g n l : ℕ) (H : Fin l → MvPolynomial (Fin g) k) (W : Submodule k (Fin g → k)) (v : Fin g → k) (i₁ : Fin l),
    (∀ j, (H j).IsHomogeneous n) →
    (∀ y : Fin g → Ω, (∀ j, MvPolynomial.aeval y (H j) = 0) ↔ y ∈ w658306 Ω W) →
    MvPolynomial.eval v (H i₁) ≠ 0 →
    ∀ y : Fin g → Ω, (∀ κ, MvPolynomial.aeval y (w373309 n v (H i₁) H κ) = 0) ↔
      y ∈ w658306 Ω (W ⊔ Submodule.span k {v})

def w607858 : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  (g N : ℕ) (R : MvPolynomial (Fin g) k) (l : Fin g → k), l ≠ 0 → R.IsHomogeneous N →
    (∀ w : Fin g → k, ∑ i, l i * w i = 0 → w031826 R w) →
    (∀ y : Fin g → Ω, MvPolynomial.aeval y R = 0 ↔
      y ∈ w658306 Ω (Submodule.span k {w : Fin g → k | ∑ i, l i * w i = 0})) →
    ∃ c : k, c ≠ 0 ∧ R = MvPolynomial.C c * (∑ i, MvPolynomial.C (l i) * MvPolynomial.X i) ^ N

end w439130.w843312
