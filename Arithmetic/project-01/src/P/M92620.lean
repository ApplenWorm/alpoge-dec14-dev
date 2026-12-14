import P.M62008

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 w439130.w906888.v602443

def w968291 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.w199037 ℓ (U ⊓ U') = A.B.w199037 ℓ U ⊓ A.B.w199037 ℓ U'

def w497794 : Prop :=
  ∀ (A : v166225) (U U' : A.M.Sub Unit), A.v968609 U → A.v968609 U' →
    (∀ ℓ : Nat.Primes, (A.v132842 ℓ).T.rel (A.B.w199037 ℓ (U ⊔ U')) (A.B.w199037 ℓ U ⊔ A.B.w199037 ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.w640768 ℓ U U'

def w858607 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.v968609 U → A.v968609 U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.w640768 ℓ U U' ≤ A.B.w628717 q U U'

def w738644 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) (a : A.v129527) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.w928336 ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * w919496.rel U U'

def w267140 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) (a : A.v129527) (U U' V : A.M.Sub Unit), a ≠ 0 → A.v968609 U → A.v968609 U' →
    A.B.w928336 ℓ a (U ⊔ U') V ≤ A.B.w928336 ℓ a U V + A.B.w928336 ℓ a U' V + A.B.w640768 ℓ U U'

def w625538 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) (a : A.v129527) (U U' V : A.M.Sub Unit), a ≠ 0 → A.v968609 U → A.v968609 U' →
    A.B.w928336 ℓ a V (U ⊓ U') ≤ A.B.w928336 ℓ a V U + A.B.w928336 ℓ a V U' + A.B.w640768 ℓ U U'

def w914694 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) (a : A.v129527) (U U' : A.M.Sub Unit), a ≠ 0 → A.v968609 U → A.v968609 U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * w919496.rel U U' ≤
      A.B.w928336 ℓ a U U' + A.B.w640768 ℓ U U'

def w132129 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 →
    w370835 a = ∑ ℓ ∈ w075803.v232698.v928440 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    w691912 q a = ∑ ℓ ∈ (w075803.v232698.v928440 (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)

def w410790 : Prop := w738644 → w132129 → w589591

def w524128 : Prop := w267140 → w625538 → w914694 → w132129 → w858607 → w994861

end w439130.w906888.v602443.w961244
