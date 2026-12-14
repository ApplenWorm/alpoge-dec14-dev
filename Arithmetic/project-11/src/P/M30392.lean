import P.M02387
import P.M40965
import P.M72334
import P.M80029

namespace w403962.w180618
open w439130
open D Polynomial

private theorem w133175 {F : Type} [Field F] [CharZero F] {f : F[X]}
    (hf : f ≠ 0) :
    ∃ j ≤ f.natDegree, f.eval (j : F) ≠ 0 := by
  by_contra! H
  apply hf
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero f (ι := Fin (f.natDegree + 1))
    (f := fun i => ((i : ℕ) : F)) (fun i k hik => Fin.ext (Nat.cast_injective hik))
    (fun i => H i (Nat.lt_succ_iff.mp i.2)) ?_
  simp

theorem w174230 : w652405 (fun _ m => m + 2) := by
  intro N m a F _ _ hN ha hm f hf hfm
  have w029106 : f ≠ 0 := hf.ne_zero
  have w350689 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at ha
    · exact h
  have hN1 : 1 ≤ N := by omega
  have haN : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have w795580 : f.natDegree = a * N ∨ f.natDegree + 1 = a * N := by rw [hfm]; exact hm
  have hle : f.natDegree ≤ a * N := by omega
  obtain ⟨j, hj, w316654⟩ := w133175 w029106
  refine ⟨w484876 f (a * N) N, 1, (j : F), 0, ⟨w350689, hN, w100841 f hN1,
    MvPolynomial.isHomogeneous_zero _ _ _, w794785 hf hN1 w795580 haN,
        fun h h1 h2 => ?_⟩,
    ?_, fun s t hst => ?_⟩
  · rw [w706150 hf hN1 w795580 w316654 h1 h2, zero_add]
    have h3 : 3 * N ≤ a * (N - 1) * N := Nat.mul_le_mul_right N ha
    have h4 : a * N * (N - 1) = a * (N - 1) * N := by ring
    omega
  · have hG := w032294 (N := N) hle hN1
    have hU : 0 ≤ v074802 f := Finset.sum_nonneg fun _ _ =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have h1 : w351061.ht (1 : F) = 0 := by simp [w351061.ht, Height.logHeight₁_one]
    have h0 : v088786 (0 : w387038 F) = 0 := by simp [v088786]
    have hj' : w351061.ht (j : F) ≤ m := by
      have h := w897473.w041655 (0 : F) j
      rw [zero_add, show w351061.ht (0 : F) = 0 by
          simp [w351061.ht, Height.logHeight₁_zero], zero_add] at h
      have hl : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      have hjm : (j : ℝ) ≤ m := by exact_mod_cast hfm ▸ hj
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    push_cast
    rw [h1, h0]
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hU]
  · rw [w987506 hle, hst, sub_self]

end w403962.w180618
