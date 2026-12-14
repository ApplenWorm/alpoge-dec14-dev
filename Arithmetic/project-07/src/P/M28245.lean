module

public import P.M54509
import P.M78307

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w439130.E.w175802
open w357961 w357961.w075803 w357961.w560388 w903466 w919496
open w357961.w075803.v232698 (v928440)

namespace w444469

theorem w939353 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ v928440 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem w959417 {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem w149522 {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

end w444469

open w444469 in
theorem v357555 : w926895 := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold w862484
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [w939353]
    unfold w862484
    exact w959417 fun ℓ => w927660.w904228 ℓ (w149522 hφ ℓ) U U'

open w444469 in
theorem e2 : v297605 := by
  intro A m φ U U' w070701 hφ
  simp only [w862484, ← Finset.sum_add_distrib, ← mul_add]
  exact w959417 fun ℓ => w927660.w293169 ℓ (w149522 hφ ℓ) U U' w070701

end w439130.E.w175802
