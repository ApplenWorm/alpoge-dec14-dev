import P.M89658
import P.M40766
import P.M77512

open scoped NNReal
namespace w439130.w906888.w682013.v992012

variable {A : v166225} {n : ℕ} {K : v479324 A n}

theorem v479324.w306008.w981560 (hN : K.w306008) (I : K.C) : 0 ≤ K.v187697 I ∧ K.v187697 I ≤ K.x := by
  unfold v479324.v187697
  split_ifs
  exacts [⟨le_rfl, hN.w846178.2.2.2.2.2⟩, ⟨hN.w846178.2.2.2.2.2, le_rfl⟩]

theorem v479324.w306008.w479782 (hN : K.w306008) (t : ℝ) (I : K.C) : K.w654594 t I ≤ K.J / (K.Q : ℝ) ^ 12 - K.v187697 I := by
  unfold v479324.w654594
  split_ifs
  · exact le_rfl
  · linarith [(hN.w981560 I).2, hN.flat.2, hN.w705503, div_pos hN.w705503 (hN.w654653 12)]

theorem v479324.w306008.w579607 (hN : K.w306008) {t c : ℝ} {I : K.C} {z : ℤ} (ht : t < 3 * K.x) (hc : c ≤ 100)
    (hz : |(z : ℝ)| ≤ c * (Real.exp t * Real.exp (K.w654594 t I))) : z = 0 := by
  have w513829 : 100 ≤ K.J := by
    have h := hN.v170258 hN.w705503.le (show 0 < 60 by norm_num)
    rw [pow_zero, div_one] at h
    linarith [hN.w846178.1, hN.w846178.2.1, hN.w846178.2.2.1]
  have h₁ : Real.exp t * Real.exp (K.w654594 t I) ≤ Real.exp (-K.J) := by
    rw [← Real.exp_add, v479324.w654594, if_neg ht.not_ge]
    exact Real.exp_le_exp.2 (by linarith [hN.flat.2])
  have h₂ : 100 * Real.exp (-K.J) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp K.J]
  have h₃ := (hz.trans (mul_le_mul hc h₁ (by positivity) (by norm_num))).trans_lt h₂
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h₃)

theorem w617458 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0} (hN : K.w306008)
    (hR : w240415 K dep τ) {R : v162585 K dep τ} {q : Nat.Primes} {m : ℕ} (hg : w767388 R q m) {l : ι}
    (h : top K τ l ≠ v153280 K τ l) : (m * v153280 K τ l : ℕ) * Real.log (q : ℕ) < 3 * K.x := by
  refine lt_of_le_of_lt ?_ (not_le.1 fun h' => h ((hR.top_mem l).2.2.2 h'))
  rw [Nat.cast_mul, mul_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left (hg.hi.trans (by linarith [hN.w846178.1])) (Nat.cast_nonneg _)

end w439130.w906888.w682013.v992012
