import Mathlib
import P.M55075
import P.M58891

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.M.w819004

open MvPolynomial w733392 w733392.M w733392.M.w367814

open MvPolynomial w733392 w733392.M w733392.M.w367814

theorem w011529 (p r c : Fin 3) : V ℚ p (w227202 ℚ r c) = 0 := by
  have hl : ∀ q : Fin 3, V ℚ q (X 0) = 0 := by
    intro q; fin_cases q <;> simp [V, w505619, w917688, w452125]
  have ha : ∀ q : Fin 3, V ℚ q (X 1) = 0 := by
    intro q; fin_cases q <;> simp [V, w505619, w917688, w452125]
  have h2 : V ℚ p (2 : w550267 ℚ) = 0 := v720774 ℚ _
  fin_cases r <;> fin_cases c <;>
    simp [w227202, w279570, w234395, w192082, w545725, Derivation.leibniz, hl, ha, h2]

theorem w274781 (j : ℕ) : ∀ (p m c : Fin 3), V ℚ p (w637756 j m c) = 0 := by
  induction j with
  | zero =>
    intro p m c
    by_cases w171211 : m = c
    · subst w171211; simp [w637756]
    · simp [w637756, w171211]
  | succ j ih =>
    intro p m c
    simp only [w637756, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, map_add, map_sum,
      Derivation.leibniz, w491573, ih, w011529, smul_zero, add_zero, Finset.sum_const_zero,
      map_zero, mul_zero]


theorem w595327 (b : w550267 ℚ) (j : ℕ) :
    ((j.factorial : ℚ)⁻¹) • (D ℚ)^[j + 1] b =
      ((j : w550267 ℚ) + 1) * (((j + 1).factorial : ℚ)⁻¹ • (D ℚ)^[j + 1] b) := by
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
  congr 1
  rw [show ((j : w550267 ℚ) + 1) = algebraMap ℚ (w550267 ℚ) ((j + 1 : ℕ) : ℚ) by simp, ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  have h1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : ((j.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

open MvPolynomial w733392 w733392.M

section G
variable {w927159 K : Type} [Field w927159] [Field K] [Algebra w927159 K]

theorem w519247 (w396367 : Derivation w927159 K K) (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map w396367 = A.map w396367 * B + A * B.map w396367 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem w103940 (w396367 : Derivation w927159 K K) (l : K) (n : Fin 3 → K) (w943200 : Matrix (Fin 3) (Fin 3) K)
    (h2 : ∀ i, (w268184 w396367 l n * w943200) i 2 = w120220 w396367 l (w120220 w396367 l (w120220 w396367 l n)) i)
    (h0 : ∀ r, w943200 r 0 = ![0, 1, 0] r) (h1 : ∀ r, w943200 r 1 = ![0, 0, 1] r) :
    (w268184 w396367 l n).map w396367 - w396367 l • (w934579 l * w268184 w396367 l n) = w268184 w396367 l n * w943200 := by
  ext i j
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h0, w268184, w120220, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h1, w268184, w120220, Matrix.mulVec, dotProduct]
  · show _ = (w268184 w396367 l n * w943200) i 2
    rw [h2 i]
    simp [Matrix.mul_apply, Fin.sum_univ_three, w268184, w120220, Matrix.mulVec, dotProduct]

end G


end w733392.M.w819004

namespace w733392.M

open MvPolynomial w733392.M.w819004

theorem w377605 : w463390 := by
  intro k j
  ext m c
  simp [w733392.M.w819004.w274781]

theorem w391667 : w364527 := by
  intro b
  refine ⟨PowerSeries.ext fun j => ?_, PowerSeries.ext fun j => ?_⟩
  · simp only [w098693, w917679, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, Derivation.map_smul,
      ← Function.iterate_succ_apply' (D ℚ)]
    rw [w595327 b j, mul_comm]
  · simp only [w917679, PowerSeries.coeff_mk, PowerSeries.coeff_derivative,
      ← Function.iterate_succ_apply (D ℚ)]
    rw [w595327 b j, mul_comm]

theorem w498473 : w796501 := by
  intro w927159 K _ _ _ w396367 l l' n n' w557112 hyp
  set w536022 := w268184 w396367 l n with w194011
  set w628830 := w268184 w396367 l' n' with w285249
  set v := w120220 w396367 l (w120220 w396367 l (w120220 w396367 l n))
  have hU : IsUnit w536022.det := isUnit_iff_ne_zero.mpr w557112
  let w943200 : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r j => (![![0, 1, 0] r, ![0, 0, 1] r, (w536022⁻¹.mulVec v) r] : Fin 3 → K) j
  have hS0 : ∀ r, w943200 r 0 = ![0, 1, 0] r := fun r => rfl
  have hS1 : ∀ r, w943200 r 1 = ![0, 0, 1] r := fun r => rfl
  have hcol : ∀ (A : Matrix (Fin 3) (Fin 3) K) i, (A * w943200) i 2 = (A.mulVec (w536022⁻¹.mulVec v)) i := by
    intro A i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, w943200]
  have hT : w536022.map w396367 - w396367 l • (w934579 l * w536022) = w536022 * w943200 := by
    apply w103940 w396367 l n w943200 _ hS0 hS1
    intro i
    rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have hT' : w628830.map w396367 - w396367 l' • (w934579 l' * w628830) = w628830 * w943200 := by
    apply w103940 w396367 l' n' w943200 _ hS0 hS1
    intro i
    rw [hcol, Matrix.inv_def, Matrix.smul_mulVec, Matrix.mulVec_smul, ← hyp, smul_smul,
      Ring.inverse_mul_cancel _ hU, one_smul]
  set Ps := w628830 * w536022⁻¹
  have hPN : Ps * w536022 = w628830 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]
  have key : Ps.map w396367 * w536022 = (w396367 l' • (w934579 l' * Ps) - w396367 l • (Ps * w934579 l)) * w536022 := by
    have e1 := w519247 w396367 Ps w536022
    rw [hPN] at e1
    have e2 : w628830.map w396367 = w396367 l' • (w934579 l' * w628830) + w628830 * w943200 := by rw [← hT']; abel
    have w694113 : w536022.map w396367 = w396367 l • (w934579 l * w536022) + w536022 * w943200 := by rw [← hT]; abel
    rw [w694113, e2, Matrix.mul_add, ← Matrix.mul_assoc Ps w536022 w943200, hPN, Matrix.mul_smul] at e1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (w934579 l') Ps w536022, hPN,
      Matrix.mul_assoc Ps (w934579 l) w536022]
    rw [← sub_eq_zero] at e1 ⊢
    rw [← neg_eq_zero, ← e1]
    abel
  have := congrArg (· * w536022⁻¹) key
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU] using this

end w733392.M
