import P.M55802
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w608183.w646213
open Matrix Finset
variable {n : ℕ} {A B J V G θ P : Matrix (Fin n) (Fin n) ℝ} {m η : ℝ}
open scoped Matrix.Norms.Frobenius
open Polynomial in
theorem w520185 [w399838.T.Sc] (n : ℕ) : ∃ c : ℕ → ℚ, c 0 = 0 ∧ c 1 = 1 ∧ (∀ k < n + 2, ∃ w : ℤ, w.natAbs ≤ (n + 1).factorial ∧ (w : ℚ) = ((n + 1).factorial : ℤ) * c k) ∧ ∀ (u : ℕ → ℚ) (v : ℕ → ℕ → ℚ),
    (∀ t : ℕ, ∑ k ∈ range (n + 1), t.choose k * u k = ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1), t.choose k * (t.choose l * v k l)) →
    ∑ k ∈ range (n + 1), c k * u k = ∑ k ∈ range (n + 1), c k * v k 0 + ∑ k ∈ range (n + 1), c k * v 0 k := by
  obtain ⟨b, w277002, w747348, w583709, hb⟩ : ∃ b : ℕ → ℚ[X], b 0 = 1 ∧ b 1 = X ∧ (∀ k < n + 2, ∃ w : ℤ, w.natAbs ≤ (n + 1).factorial ∧
      (w : ℚ) = ((n + 1).factorial : ℤ) * (b k).derivative.eval 0) ∧ ∀ t k : ℕ, (b k).eval (t : ℚ) = t.choose k :=
    ⟨fun k => C (k.factorial : ℚ)⁻¹ * descPochhammer ℚ k, by simp, by simp, (v078156 · n), fun t k => by
      rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero)]⟩
  refine ⟨fun k => (b k).derivative.eval 0, by simp [w277002], by simp [w747348], w583709, fun u v h => ?_⟩
  have e : ∑ k ∈ range (n + 1), b k * C (u k) = ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1), b k * (b l * C (v k l)) :=
    eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem Nat.cast_injective fun t => by
      simp only [Set.mem_setOf_eq, eval_finset_sum, eval_mul, eval_C, hb, h])
  have z : ∀ k, (b k).eval 0 = if k = 0 then 1 else 0 := fun k => by
    have := hb 0 k
    rcases k with _ | k <;> simpa using this
  have := congrArg (fun p : ℚ[X] => p.derivative.eval 0) e
  simpa [derivative_sum, eval_finset_sum, z, sum_add_distrib] using this
theorem w084413 [w399838.T.Sc] (n : ℕ) : ∃ w : ℕ → ℤ, w 0 = 0 ∧ w 1 ≠ 0 ∧ (∀ k < n + 2, (w k).natAbs ≤ (n + 1).factorial) ∧ ∀ (r : ℕ) (ad : (Fin r → ℚ) →ₗ[ℚ] Matrix (Fin r) (Fin r) ℚ)
    (N E : Matrix (Fin r) (Fin r) ℚ), N ^ n = 0 → E = ∑ k ∈ range (n + 1), (w k : ℚ) • N ^ k →
    (∀ (t : ℕ) x, (1 + N) ^ t * ad x = ad ((1 + N) ^ t *ᵥ x) * (1 + N) ^ t) → ∀ x, ad (E *ᵥ x) = E * ad x - ad x * E := by
  obtain ⟨c, c0, c1, hd, hc⟩ := w520185 n
  choose! w w821038 hw using hd
  have d0 : ((n + 1).factorial : ℤ) ≠ 0 := by positivity
  generalize ((n + 1).factorial : ℤ) = d at hw d0
  refine ⟨w, by simpa [c0] using hw 0 (by omega), fun z => d0 ?_, w821038, fun r ad N E z e h x => ?_⟩
  · have := hw 1 (by omega)
    rw [z, c1, mul_one] at this
    exact_mod_cast this.symm
  have p : ∀ t : ℕ, (1 + N) ^ t = ∑ k ∈ range (n + 1), (t.choose k : ℚ) • N ^ k := fun t => by
    rw [add_comm, (Commute.one_right N).add_pow]
    simp only [one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ]
    exact (sum_subset (range_mono (by omega : t + 1 ≤ t + n + 1)) fun k _ a => by
      rw [Nat.choose_eq_zero_of_lt (by simpa using a), Nat.cast_zero, zero_smul]).trans
      (sum_subset (range_mono (by omega)) fun k _ a => by rw [pow_eq_zero_of_le (by simp at a; omega) z, smul_zero]).symm
  have e' : E = (d : ℚ) • ∑ k ∈ range (n + 1), c k • N ^ k := by
    rw [e, smul_sum]
    exact sum_congr rfl fun k a => by rw [hw k (by simp at a; omega), mul_smul]
  rw [e', smul_mulVec, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  refine congrArg _ (eq_sub_of_add_eq' (Matrix.ext fun i j => ?_))
  have := hc (fun k => (N ^ k * ad x) i j) (fun k l => (ad (N ^ l *ᵥ x) * N ^ k) i j) fun t => by
    have := congrFun₂ (h t x) i j
    simpa only [p, sum_mul, sum_mulVec, smul_mulVec, map_sum, map_smul, mul_sum, smul_mul_assoc, mul_smul_comm, smul_sum,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using this
  simpa only [sum_mul, sum_mulVec, smul_mulVec, map_sum, map_smul, mul_sum, smul_mul_assoc, mul_smul_comm, pow_zero, mul_one, one_mulVec,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using this.symm
end w581521.w608183.w646213
