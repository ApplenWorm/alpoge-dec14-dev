import P.M92620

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
  have hlen : ∀ W W', A.B.w955899 q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.w928336 ℓ a W W' := fun W W' => by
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
