module
public import P.M91011

@[expose] public section

namespace w439130.V.w052580

open MvPolynomial

structure w475708 (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] w475708.isPrime

namespace w475708

variable {k : Type} [Field k] (V : w475708 k)

abbrev w045115 : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

noncomputable def v724479 (i : Fin (V.M + 1)) : V.w045115 :=
  algebraMap _ V.w045115 (Ideal.Quotient.mk V.ideal (X i))

noncomputable def v777681 : IntermediateField k V.w045115 :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.v724479 i / V.v724479 j}

def w884527 {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

def w023794 (F : Type) [Field F] [Algebra k F] : Prop :=
  ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
    ∀ x : Fin (V.M + 1) → F, V.w884527 x → aeval x G = 0

instance [CharZero k] : CharZero V.v777681 :=
  charZero_of_injective_algebraMap (algebraMap k V.v777681).injective

end w475708

structure v827334 (k K : Type) [Field k] [Field K] [Algebra k K] where
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  w501751 : IntermediateField.adjoin k (Set.range x) = ⊤

namespace v827334

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : v827334 k K)

def w667821 (b : Fin (Y.M + 1)) : Subalgebra k K :=
  Algebra.adjoin k (Set.range fun i => Y.x i / Y.x b)

def w461946 (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.w667821 b)) : Set K :=
  {y | ∃ s : Y.w667821 b, s ∉ q.asIdeal ∧ (s : K) * y ∈ Y.w667821 b}

def w512270 : Prop :=
  ∀ b (q : PrimeSpectrum (Y.w667821 b)), IsRegularLocalRing (Localization.AtPrime q.asIdeal)

def w755449 (n : ℕ) : Prop :=
  Y.w512270 ∧ ∀ b (q : PrimeSpectrum (Y.w667821 b)), ∃ y : Fin n → K,
    (∀ i, y i ∈ Y.w461946 b q) ∧ ∀ z ∈ Y.w461946 b q, ∃ c : Fin n → K,
      (∀ i, c i ∈ Y.w461946 b q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)

end v827334

section w874488

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def w730142 (A : Subalgebra k K) (q : PrimeSpectrum A) : Set K :=
  {y | ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A}

def w372872 (n : ℕ) (A : Subalgebra k K) : Prop :=
  A.FG ∧ (∀ y : K, ∃ a s : K, a ∈ A ∧ s ∈ A ∧ s ≠ 0 ∧ y = a / s) ∧
    (∀ q : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime q.asIdeal)) ∧
      ∀ q : PrimeSpectrum A, ∃ y : Fin n → K, (∀ i, y i ∈ w730142 A q) ∧
        ∀ z ∈ w730142 A q, ∃ c : Fin n → K, (∀ i, c i ∈ w730142 A q) ∧
          KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)

end w874488

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

noncomputable def w172914 (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
abbrev w187923 (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

def w818004 (n m : ℕ) (S : Set K) (ω : w187923 k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => w172914 k n (z a e) : w187923 k K n m)

variable (K) in
def w502629 (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

def w556954 (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

def w816067 (n m : ℕ) (ω : Fin (n + 1) → w187923 k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
def w776944 (n : ℕ) : Prop :=
  w502629 k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → w187923 k K n m), w816067 k n m ω ∧
    ∀ i (O : ValuationSubring K), w556954 k n O → w818004 k n m (O : Set K) (ω i)

variable {k} in
def v827334.w311966 (Y : v827334 k K) (n : ℕ) : Prop :=
  w502629 k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → w187923 k K n m), w816067 k n m ω ∧
    ∀ i b (q : PrimeSpectrum (Y.w667821 b)), w818004 k n m (Y.w461946 b q) (ω i)

end w439130.V.w052580
