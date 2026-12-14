module
public import P.M56807

@[expose] public section

namespace w439130.V.w052580

open MvPolynomial Module w351061

def w610358 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w475708 k) (n : ℕ), 0 < n →
    w776944 k V.v777681 n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.w023794 F

def w342689 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w475708 k) (n : ℕ), 0 < n →
    ∀ Y : v827334 k V.v777681, Y.w311966 n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.w023794 F

def w612203 (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) : Prop :=
  w502629 k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → w187923 k K n m), w816067 k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      w818004 k n m (O : Set K) (ω i)

def w024004 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w475708 k) (n : ℕ), 0 < n →
    w612203 k V.v777681 n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.w023794 F

def w282382 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ), w502629 k K n →
    Nonempty (v827334 k K) → ∃ (J : ℕ) (A : Fin J → Subalgebra k K), (∀ j, w372872 n (A j)) ∧
      ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ j, ∀ a ∈ A j, (a : K) ∈ O

def w930427 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ),
    w502629 k K n → w502629 ℚ K n

def w394570 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), w502629 ℚ K n →
    Nonempty (Basis (Fin n) K (Derivation ℚ K K))

def w892421 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n m : ℕ)
    (w107538 : Basis (Fin n) K (Derivation ℚ K K)), ∃ ev : w187923 k K n m →ₗ[K] K,
      Function.Injective ev ∧ ∀ z : Fin m → Fin n → K,
        ev (PiTensorProduct.tprod K fun e => w172914 k n (z e)) =
          ∏ e, (Matrix.of fun i j => w107538 j (z e i)).det

def w520654 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : P.K), (∀ b q, ∃ (t : ℕ) (c : Fin t → P.K)
    (z : Fin t → Fin m → Fin P.n → P.K), (∀ a, P.w317210 b q (c a)) ∧
      (∀ a e i, P.w317210 b q (z a e i)) ∧
        f = ∑ a, c a * ∏ e, (Matrix.of fun i j => P.w107538 j (z a e i)).det) →
    P.w248041 m 0 f

def w940241 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
    (Y : v827334 k K), 0 < n → Y.w311966 n → ∀ (F : Type) [Field F] [NumberField F],
      ∃ A : Subalgebra ℚ K, A.FG ∧ IsEmpty (A →ₐ[ℚ] F)

def w193880 : Prop :=
  w610495 → w930427 → w394570 → w892421 → w520654 →
    w940241

def w608730 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w475708 k) (F : Type) [Field F]
    [NumberField F] [Algebra k F] (A : Subalgebra ℚ V.v777681), A.FG →
      IsEmpty (A →ₐ[ℚ] F) → V.w023794 F

def w508468 : Prop :=
  ∀ (k : Type) [Field k] (V : w475708 k), Nonempty (v827334 k V.v777681)

def w801141 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Nonempty (v827334 k K) → ∀ (J : ℕ)
    (A : Fin J → Subalgebra k K), (∀ j, (A j).FG) →
      (∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
        ∃ j, ∀ a ∈ A j, (a : K) ∈ O) →
      ∃ Y : v827334 k K, ∀ b (q : PrimeSpectrum (Y.w667821 b)),
        ∃ j, ∃ p : PrimeSpectrum (A j), w730142 (A j) p ⊆ Y.w461946 b q

def w960877 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m r : ℕ) (ω : Fin r → w187923 k K n m),
    Nonempty (v827334 k K) →
      (∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
        w818004 k n m (O : Set K) (ω i)) →
      ∃ Y : v827334 k K, ∀ i b (q : PrimeSpectrum (Y.w667821 b)),
        w818004 k n m (Y.w461946 b q) (ω i)

def w530084 : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A],
    (∀ P : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime P.asIdeal)) →
      IsIntegrallyClosed A

def w745540 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
    w372872 n A → ∀ (q : PrimeSpectrum A) (y : K),
      (∀ p : PrimeSpectrum A, p ≤ q → p.asIdeal.height = 1 → y ∈ w730142 A p) → y ∈ w730142 A q

def w385554 : Prop := w530084 → w745540

def w991952 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
    w372872 n A → w502629 k K n → ∀ p : PrimeSpectrum A, p.asIdeal.height = 1 →
      ∃ O : ValuationSubring K, w556954 k n O ∧ (O : Set K) = w730142 A p

def w330179 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) (A : Subalgebra k K)
    (q : PrimeSpectrum A) (y : Fin n → K), (∀ i, y i ∈ w730142 A q) →
      (∀ z ∈ w730142 A q, ∃ c : Fin n → K, (∀ i, c i ∈ w730142 A q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)) →
      ∀ p : PrimeSpectrum A, p ≤ q → ∀ ω : w187923 k K n m,
        w818004 k n m (w730142 A p) ω → ∃ h ∈ w730142 A p,
          ω = h • (PiTensorProduct.tprod K fun _ => w172914 k n y : w187923 k K n m)

def w690212 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) (ω : w187923 k K n m),
    w818004 k n m Set.univ ω

def w613402 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n m : ℕ) (A : Subalgebra k K),
    w372872 n A → w502629 k K n → ∀ ω : w187923 k K n m,
      (∀ O : ValuationSubring K, w556954 k n O → w818004 k n m (O : Set K) ω) →
        ∀ q : PrimeSpectrum A, w818004 k n m (w730142 A q) ω

def w111813 : Prop :=
  w745540 → w991952 → w330179 → w690212 →
    w613402

def w089004 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (Y : v827334 k K),
    Y.w311966 n → w776944 k K n

def w965742 : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (Y : v827334 ℚ K), Y.w311966 1

def w563753 : Prop :=
  ∀ V : w475708 ℚ, V.M = 1 → V.ideal = ⊥ → ¬ V.w023794 ℚ

end w439130.V.w052580
