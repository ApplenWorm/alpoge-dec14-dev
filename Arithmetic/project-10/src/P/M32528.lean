module
public import P.M43053

@[expose] public section

namespace w439130.w966260.w249689

open MvPolynomial

theorem w188585 {x : ℤ} {A : ℝ} (h : v023688 x ≤ A) : |(x : ℝ)| ≤ Real.exp A :=
  (le_max_right _ _).trans
    ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left 1 |(x : ℝ)|))).1 h)

theorem w890767 {ι : Type} [Fintype ι] {F : MvPolynomial ι ℤ} {k : ℕ}
    (hF : F.totalDegree ≤ k) {d : ι →₀ ℕ} (hd : d ∈ F.support) : ∑ i, d i ≤ k := by
  have h1 := le_totalDegree hd
  have h2 : d.sum (fun _ e => e) = ∑ i, d i := Finsupp.sum_fintype d _ (fun _ => rfl)
  omega

theorem w097070 {ι : Type} [Fintype ι] (z : ι → ℤ) (d : ι →₀ ℕ) (k : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hz : ∀ l, |(z l : ℝ)| ≤ Real.exp B) (hd : ∑ i, d i ≤ k) :
    |∏ i, (z i : ℝ) ^ d i| ≤ Real.exp (k * B) := by
  rw [Finset.abs_prod]
  calc ∏ i, |(z i : ℝ) ^ d i| ≤ ∏ i, Real.exp B ^ d i := by
        gcongr with i
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _
    _ = Real.exp ((∑ i, d i : ℕ) * B) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul]
    _ ≤ Real.exp (k * B) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hB)

theorem w797177 {ι : Type} [Fintype ι] {F : MvPolynomial ι ℤ} {k : ℕ}
    (hF : F.totalDegree ≤ k) : F.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have h : F.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
    · intro d hd
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      intro i
      have h1 := w890767 hF (hd : d ∈ F.support)
      have h2 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · intro a _ b _ hab
      exact DFunLike.coe_injective hab
  simpa [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ] using h

theorem w376017 {ι : Type} [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ)
    (hF : F.totalDegree ≤ k) (hB : 0 ≤ B) (hc : ∀ a, v023688 (F.coeff a) ≤ A) (hz : ∀ l, v023688 (z l) ≤ B) :
    |(eval z F : ℝ)| ≤ F.support.card * Real.exp (A + k * B) := by
  have h : (eval z F : ℝ) = ∑ d ∈ F.support, (F.coeff d : ℝ) * ∏ i, (z i : ℝ) ^ d i := by
    simp only [eval_eq', Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_pow]
  rw [h]
  calc |∑ d ∈ F.support, (F.coeff d : ℝ) * ∏ i, (z i : ℝ) ^ d i|
      ≤ ∑ d ∈ F.support, |(F.coeff d : ℝ) * ∏ i, (z i : ℝ) ^ d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ F.support, Real.exp (A + k * B) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [abs_mul, Real.exp_add]
        exact mul_le_mul (w188585 (hc d))
          (w097070 z d k B hB (fun l => w188585 (hz l)) (w890767 hF hd))
          (abs_nonneg _) (Real.exp_pos _).le
    _ = F.support.card * Real.exp (A + k * B) := by rw [Finset.sum_const, nsmul_eq_mul]

theorem w345416 : w956705 := by
  intro ι _ F z k A B hF hA hB hc hz
  have hE := w376017 F z k A B hF hB hc hz
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcard : (F.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ Fintype.card ι := by
    exact_mod_cast w797177 hF
  have w578897 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ Fintype.card ι := one_le_pow₀ (by linarith)
  have hAB : 0 ≤ A + k * B := by have := mul_nonneg w532320 hB; linarith
  have w603626 : (1 : ℝ) ≤ Real.exp (A + k * B) := Real.one_le_exp hAB
  have hM : max 1 |(eval z F : ℝ)| ≤ ((k : ℝ) + 1) ^ Fintype.card ι * Real.exp (A + k * B) := by
    apply max_le
    · nlinarith
    · exact hE.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)
  have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ Fintype.card ι := by positivity
  have w463900 : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) + 1 by positivity)
    linarith
  have hN : (Fintype.card ι : ℝ) * Real.log ((k : ℝ) + 1) ≤ Fintype.card ι * k :=
    mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg _)
  unfold v023688
  calc Real.log (max 1 |(eval z F : ℝ)|)
      ≤ Real.log (((k : ℝ) + 1) ^ Fintype.card ι * Real.exp (A + k * B)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hM
    _ = Fintype.card ι * Real.log ((k : ℝ) + 1) + (A + k * B) := by
        rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    _ ≤ A + k * B + k * Fintype.card ι := by linarith

end w439130.w966260.w249689
