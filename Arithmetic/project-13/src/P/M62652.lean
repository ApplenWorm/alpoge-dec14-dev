import P.M35333

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 w439130.w906888.v602443

def w968291 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.w199037 ℓ (U ⊓ U') =
      A.B.w199037 ℓ U ⊓ A.B.w199037 ℓ U'

def w497794 : Prop :=
  ∀ (A : v166225) (U U' : A.M.Sub Unit), A.v968609 U → A.v968609 U' →
    (∀ ℓ : Nat.Primes, (A.v132842 ℓ).T.rel (A.B.w199037 ℓ (U ⊔ U')) (A.B.w199037 ℓ U ⊔ A.B.w199037 ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.w640768 ℓ U U'

def w858607 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.v968609 U →
      A.v968609 U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.w640768 ℓ U U' ≤ A.B.w628717 q U U'

def w738644 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) (a : A.v129527) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.w928336 ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F *
        w919496.rel U U'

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

def w524128 : Prop := w267140 → w625538 → w914694 → w132129 → w858607 →
    w994861

end w439130.w906888.v602443.w961244

end

end

namespace w439130.w906888.v602443.w961244
open w439130.w906888.v602443

theorem w092799 (assemble : w410790) (le : w738644) (w474366 : w132129) :
    w589591 :=
  assemble le w474366

theorem w258321 (assemble : w524128) (w685139 : w968291) (summable : w497794)
    (w475172 : w497794 → w858607) (sup : w497794 → w267140)
    (inf : w968291 → w497794 → w625538) (lower : w497794 → w914694)
    (w474366 : w132129) :
    w994861 :=
  assemble (sup summable) (inf w685139 summable) (lower summable) w474366 (w475172 summable)

end w439130.w906888.v602443.w961244

noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 w439130.w906888 w439130.w906888.w682013

theorem w685139 : w968291 := by
  intro A ℓ U U'
  have h := A.B.w373948 ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : w837720 A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [v747052.Sub.w814341] using h

end w439130.w906888.v602443.w961244

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 w439130.w906888.v602443

namespace w524128

theorem w728708 (s : Finset Nat.Primes) {f g : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * g ℓ :=
  Finset.sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (h ℓ) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))

end w524128

open w524128 in
theorem w812251 : w524128 := by
  intro sup inf lower w474366 w475172 A q a U U' V ha hU hU'
  classical
  set s := (w075803.v232698.v928440 (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := w475172 A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.w955899 q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.w928336 ℓ a W W' :=
      fun W W' => by
    simp only [w585747.w955899, hs]
  refine ⟨?_, ?_, ?_⟩
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.w928336 ℓ a (U ⊔ U') V ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.w928336 ℓ a U V + ∑ ℓ ∈ s, Real.log ℓ * A.B.w928336 ℓ a U' V +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.w640768 ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact w728708 s fun ℓ => sup A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.w928336 ℓ a V (U ⊓ U') ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.w928336 ℓ a V U + ∑ ℓ ∈ s, Real.log ℓ * A.B.w928336 ℓ a V U' +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.w640768 ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact w728708 s fun ℓ => inf A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have w535351 := (w474366 A.F q a ha).2
    have key : w691912 q a * w919496.rel U U' ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.w928336 ℓ a U U' + ∑ ℓ ∈ s, Real.log ℓ * A.B.w640768 ℓ U U' := by
      rw [w535351, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (lower A ℓ a U U' ha hU hU')
        (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    rw [hlen]
    linarith

end w439130.w906888.v602443.w961244

end

end
