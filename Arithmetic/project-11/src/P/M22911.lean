import P.M99433
import P.M24585

open scoped NNReal BigOperators

noncomputable section

namespace w403962.w683092
open w357961 w357961.w075803 w357961.w560388 w903466 w919496
open w357961.w075803.v232698 (v928440)

theorem w892853 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ v928440 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  refine Eq.trans ?_ (Finset.sum_subtype_of_mem (s := m.primeFactors) (p := Nat.Prime)
    (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    fun _ hp => Nat.prime_of_mem_primeFactors hp).symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem w582265 {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ}
    (h : ∀ ℓ, f ℓ ≤ f' ℓ) : ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem w696349 {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) :
    0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem w574378 : w546755 := by
  intro A m φ U U' hφ
  refine ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg,
    ?_⟩
  rw [w892853]
  exact w582265 fun ℓ =>
    w927660.w904228 ℓ (w696349 hφ ℓ) U U'

theorem w210938 : w293329 := by
  intro A m φ U U' w070701 hφ
  simp only [w996999, ← Finset.sum_add_distrib, ← mul_add]
  exact w582265 fun ℓ =>
    w927660.w293169 ℓ (w696349 hφ ℓ) U U' w070701

end w403962.w683092
