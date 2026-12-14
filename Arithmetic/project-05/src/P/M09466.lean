module
public import P.M96904

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

private lemma w762311 (m : ℕ) : (1 : ℝ) ≤ (w351061.w856042 m : ℝ) := by
  have h : 0 < w351061.w856042 m := by
    unfold w351061.w856042
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

private lemma w792077 (a b : ℤ) (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have h : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  exact le_max_of_le_right h

private lemma w187734 (ε : ℝ) (hε : 0 < ε) : 1 / ((⌈1 / ε⌉₊ : ℝ) + 1) ≤ ε := by
  have ht : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ (⌈1 / ε⌉₊ : ℝ) * ε := (div_le_iff₀ hε).mp ht
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma w814522 (H : ℝ) (hH : 2 ≤ H) : 1 + Real.log H ≤ (1 + 1 / Real.log 2) * Real.log H := by
  have w203211 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hH
  have h : 1 ≤ Real.log H / Real.log 2 := (one_le_div w203211).mpr hle
  have e : (1 + 1 / Real.log 2) * Real.log H = Real.log H + Real.log H / Real.log 2 := by ring
  rw [e]
  linarith

theorem w546444 : w382886 := by
  intro w264725 q ε hε
  rcases lt_or_ge q 2 with hq | hq
  · refine ⟨0, ?_⟩
    intro f _ _ H _ _ a b _ w713276
    have hb : b ≠ 0 := left_ne_zero_of_mul w713276
    have w354342 : (q : ℝ) - 1 - ε ≤ 0 := by
      have : (q : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hq
      linarith
    calc max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (w792077 a b hb) w354342
      _ ≤ H ^ (0 : ℝ) * (w351061.w856042 (b * w387988.w808530 f a b).natAbs : ℝ) := by
          rw [Real.rpow_zero, one_mul]
          exact w762311 _
  · obtain ⟨A', hA', w706694⟩ := w264725 q ⌈1 / ε⌉₊ hq
    refine ⟨q * A' * (1 + 1 / Real.log 2), ?_⟩
    intro f hsep w795580 H hH hcoeff a b hab w713276
    have hb : b ≠ 0 := left_ne_zero_of_mul w713276
    have hM := w792077 a b hb
    have w062432 := w762311 (b * w387988.w808530 f a b).natAbs
    have w456419 := w187734 ε hε
    set M := max |(a : ℝ)| |(b : ℝ)|
    set δ := 1 / ((⌈1 / ε⌉₊ : ℝ) + 1)
    set A := (q : ℝ) * A' * (1 + 1 / Real.log 2) with w948971
    set R := (w351061.w856042 (b * w387988.w808530 f a b).natAbs : ℝ)
    have w522544 : 0 ≤ δ := by positivity
    have w260099 : 0 ≤ Real.log M := Real.log_nonneg hM
    have w203211 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have w700731 : 0 ≤ Real.log H := (Real.log_pos (by linarith)).le
    have w594416 : 0 ≤ Real.log R := Real.log_nonneg w062432
    have w671926 : 0 ≤ A := by positivity
    have hB : ∀ i, Real.log (max 1 |(f.coeff i : ℝ)|) ≤ Real.log H := fun i =>
      Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (by linarith) (hcoeff i))
    have key : ((q : ℝ) - 1 - ε) * Real.log M ≤ A * Real.log H + Real.log R := by
      have hs : ((q : ℝ) - 1 - ε) * Real.log M ≤ ((q : ℝ) - 1 - δ) * Real.log M :=
        mul_le_mul_of_nonneg_right (by linarith) w260099
      have w184933 : 0 ≤ A * Real.log H := mul_nonneg w671926 w700731
      rcases le_or_gt (A' * (1 + Real.log H)) (Real.log M) with w619423 | w740289
      · have h := w706694 f w795580 hsep (Real.log H) hB a b hab w713276 w619423
        linarith
      · have h1 : ((q : ℝ) - 1 - δ) * Real.log M ≤ q * Real.log M :=
          mul_le_mul_of_nonneg_right (by linarith) w260099
        have h2 : (q : ℝ) * Real.log M ≤ q * (A' * (1 + Real.log H)) :=
          mul_le_mul_of_nonneg_left w740289.le (Nat.cast_nonneg q)
        have h3 : (q : ℝ) * A' * (1 + Real.log H) ≤ (q : ℝ) * A' * ((1 + 1 / Real.log 2) * Real.log H) :=
          mul_le_mul_of_nonneg_left (w814522 H hH) (mul_nonneg (Nat.cast_nonneg q) hA')
        have e1 : (q : ℝ) * (A' * (1 + Real.log H)) = (q : ℝ) * A' * (1 + Real.log H) := by ring
        have e2 : (q : ℝ) * A' * ((1 + 1 / Real.log 2) * Real.log H) = A * Real.log H := by
          rw [w948971]; ring
        linarith
    have w931902 : 0 < M := by linarith
    have w740734 : 0 < H := by linarith
    have w157310 : 0 < R := by linarith
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos w931902 _) (mul_pos (Real.rpow_pos_of_pos w740734 _) w157310),
      Real.log_rpow w931902, Real.log_mul (Real.rpow_pos_of_pos w740734 _).ne' w157310.ne', Real.log_rpow w740734]
    exact key

end w439130.w859866
