module
public import P.M33463
public import P.M78252

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Finset

private theorem w055666 (m : ℕ) : Real.log m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 h : (0 : ℝ) < m)
    linarith

private theorem w355891 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
  rw [Real.log_pow] at h2
  calc Real.log (m.factorial : ℝ) ≤ m * Real.log m := h2
    _ ≤ m * m := mul_le_mul_of_nonneg_left (w055666 m) (Nat.cast_nonneg _)
    _ = (m : ℝ) ^ 2 := by ring

private theorem w748575 (n R d : ℕ) :
    5 * d * n ^ 2 + d ^ 2 * n ^ 2 ≤ w029046 n R d ∧ d * n ≤ w029046 n R d ∧
      n ≤ w029046 n R d ∧
      (d * d + d * R ^ n) * n ^ 2 + d * n ^ 2 ≤ w029046 n R d ∧
      (d * d + d * R ^ n) * n ≤ w029046 n R d := by
  set X := R ^ n with hX
  set Q := (n + 1) ^ 2 * (d + 1) ^ 2 * (X + d + 2) with hQ
  have hC : w029046 n R d = 6 * Q := rfl
  have hn2 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn1 : n ≤ (n + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (n + 1))
  have w110546 : d ≤ (d + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (d + 1))
  have w311473 : d * (d + X + 1) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul w110546 (by omega)
  have w837827 : d * (d + X) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul w110546 (by omega)
  have w638617 : d * (d + 5) ≤ 6 * (d + 1) ^ 2 := by
    calc d * (d + 5) ≤ (d + 1) * (6 * (d + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * (d + 1) ^ 2 := by ring
  have hd : d ≤ (d + 1) ^ 2 * (X + d + 2) :=
    le_trans w110546 (Nat.le_mul_of_pos_right _ (by omega))
  have w146387 : (n + 1) ^ 2 * (d + 1) ^ 2 ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 5 * d * n ^ 2 + d ^ 2 * n ^ 2 = (d * (d + 5)) * n ^ 2 := by ring
      _ ≤ (6 * (d + 1) ^ 2) * (n + 1) ^ 2 := Nat.mul_le_mul w638617 hn2
      _ = 6 * ((n + 1) ^ 2 * (d + 1) ^ 2) := by ring
      _ ≤ 6 * Q := Nat.mul_le_mul_left _ w146387
      _ = _ := hC.symm
  · calc d * n ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hd hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc n ≤ (n + 1) ^ 2 := hn1
      _ ≤ (n + 1) ^ 2 * ((d + 1) ^ 2 * (X + d + 2)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n ^ 2 + d * n ^ 2 = (d * (d + X + 1)) * n ^ 2 := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul w311473 hn2
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n = (d * (d + X)) * n := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul w837827 hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm

theorem w142452 (hP : w914830) : w350318 w029046 := by
  intro n R d K _ _ hd L h₁ hL hh T w254510 w461042 hF a b x lam hS
  have w830977 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (NumberField.discr_ne_zero (K := K))
    exact_mod_cast this
  have hs1 : 1 ≤ w111614 K h₁ := by unfold w111614; linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hV : w289223 (w911996.w539137 L T w254510 w461042) a b = 0 := by simp [w289223]
    rw [hV]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Real.log_one, mul_zero, add_zero,
      abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w310177 : ∀ w, ((w911996.w539137 L T w254510 w461042).inf w).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (w254510 w i) j)).mp (hF.1 w))).ne_zero
  have w605702 := w401406 _ a b x lam hS w310177
  have w094430 : 0 < ∏ j, lam j := prod_pos fun j _ => w605702 j
  have w128625 : ∀ v : FinitePlace K, 0 < w131120 v := fun v => lt_trans one_pos (w439727 v)
  have w903080 : 0 < ∏ v ∈ T, ∏ i, w131120 v ^ a v i :=
    prod_pos fun v _ => prod_pos fun i _ => pow_pos (w128625 v) _
  have w958816 : Real.log (∏ v ∈ T, ∏ i, w131120 v ^ a v i) =
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (w131120 v) := by
    rw [Real.log_prod fun v _ => (prod_pos fun i _ => pow_pos (w128625 v) _).ne']
    refine sum_congr rfl fun v _ => ?_
    rw [Real.log_prod fun i _ => (pow_pos (w128625 v) _).ne']
    exact sum_congr rfl fun i _ => Real.log_pow _ _
  have hV : w289223 (w911996.w539137 L T w254510 w461042) a b =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
        Real.log (∏ v ∈ T, ∏ i, w131120 v ^ a v i) := by
    rw [w958816]; rfl
  have w823851 := w262757 (w911996.w539137 L T w254510 w461042) a b x lam hS
  have w744491 := w927247 L h₁ hL hh T w254510 w461042 hF
  rw [hd] at w823851 w744491
  have hF0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have w121093 : ∏ v ∈ T, ∏ i, w131120 v ^ a v i ≤
      ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
        ((n.factorial : ℝ) ^ d * Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
          (∏ j, lam j) ^ d) := by
    calc ∏ v ∈ T, ∏ i, w131120 v ^ a v i ≤
          (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((w911996.w539137 L T w254510 w461042).inf w).det ^ w.mult) *
              ∏ v ∈ T, v ((w911996.w539137 L T w254510 w461042).fin v).det)) *
            ∏ v ∈ T, ∏ i, w131120 v ^ a v i := le_mul_of_one_le_left w903080.le w744491
      _ = ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((w911996.w539137 L T w254510 w461042).inf w).det ^ w.mult) *
              (∏ v ∈ T, v ((w911996.w539137 L T w254510 w461042).fin v).det) *
              ∏ v ∈ T, ∏ i, w131120 v ^ a v i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w823851
            (pow_nonneg (mul_nonneg hF0.le (Real.exp_pos _).le) _)
  have w761728 := w180238 hP (w911996.w539137 L T w254510 w461042) a b x lam hS w310177
    (fun v _ i j => (hL _ _).1) (fun w i j => (hL _ _).2) hn
  rw [hd] at w761728
  set P := ∏ j, lam j with w799076
  set NT := ∏ v ∈ T, ∏ i, w131120 v ^ a v i with w437431
  set w508236 := ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i with w773264
  set w544176 := Real.log |(discr K : ℝ)| with w114902
  set F := (n.factorial : ℝ) with w517647
  set w391041 := F * Real.exp (n * h₁) with w606593
  set c0 : ℝ := 2 * n * 2 ^ n with w312233
  set w417289 := ((d * n).factorial : ℝ) with w594031
  set w997872 := (2 * n * Real.exp h₁) ^ (d * n) with w449180
  set w599178 := Real.sqrt |(discr K : ℝ)| ^ n with w881157
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h2n : (0 : ℝ) < 2 * n := by have : (0 : ℝ) < n := Nat.cast_pos.2 hn; linarith
  have hc0 : 0 < c0 := mul_pos h2n (pow_pos two_pos n)
  have hFa : 0 < w417289 := by rw [w594031]; exact_mod_cast Nat.factorial_pos _
  have w268925 : 0 < w997872 := pow_pos (mul_pos h2n (Real.exp_pos _)) _
  have hsq : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos.2 (abs_pos.2
    (by exact_mod_cast NumberField.discr_ne_zero (K := K)))
  have w641307 : 0 < w599178 := pow_pos hsq n
  have w717947 : 0 < w391041 := mul_pos hF0 (Real.exp_pos _)
  have w974735 : P ^ d / (c0 ^ n) ^ d ≤ Real.exp (-w508236) * (w417289 * w997872) * (NT * w599178) := by
    have h := w761728
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_pow] at h
    exact h
  have w676034 : P ^ d ≤ (c0 ^ n) ^ d * (Real.exp (-w508236) * (w417289 * w997872) * (NT * w599178)) := by
    rwa [div_le_iff₀ (pow_pos (pow_pos hc0 n) d), mul_comm] at w974735
  have hR1 : 0 < Real.exp (-w508236) * (w417289 * w997872) := mul_pos (Real.exp_pos _) (mul_pos hFa w268925)
  have w043364 : 0 < NT * w599178 := mul_pos w903080 w641307
  have w594416 : Real.log ((c0 ^ n) ^ d * (Real.exp (-w508236) * (w417289 * w997872) * (NT * w599178))) =
      Real.log ((c0 ^ n) ^ d) + -w508236 + Real.log w417289 + Real.log w997872 + Real.log NT + Real.log w599178 := by
    rw [Real.log_mul (pow_pos (pow_pos hc0 n) d).ne' (mul_pos hR1 w043364).ne',
      Real.log_mul hR1.ne' w043364.ne', Real.log_mul (Real.exp_pos _).ne' (mul_pos hFa w268925).ne',
      Real.log_exp, Real.log_mul hFa.ne' w268925.ne', Real.log_mul w903080.ne' w641307.ne']
    ring
  have w552105 : Real.log ((c0 ^ n) ^ d) = ((n : ℝ) * d) * Real.log c0 := by
    rw [← pow_mul, Real.log_pow]
    push_cast
    ring
  have w827447 : Real.log w997872 = ((d : ℝ) * n) * (Real.log (2 * n) + h₁) := by
    rw [w449180, Real.log_pow, Real.log_mul h2n.ne' (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have w865862 : Real.log w599178 = n * (w544176 / 2) := by
    rw [w881157, Real.log_pow, Real.log_sqrt (abs_nonneg _)]
  have w965550 := Real.log_le_log (pow_pos w094430 d) w676034
  rw [Real.log_pow, w594416, w552105, w827447, w865862] at w965550
  have w831488 : 0 < F ^ d * Real.exp w508236 := mul_pos (pow_pos hF0 d) (Real.exp_pos _)
  have hL2 : 0 < F ^ d * Real.exp w508236 * P ^ d := mul_pos w831488 (pow_pos w094430 d)
  have w789674 := Real.log_le_log w903080 w121093
  rw [Real.log_mul (pow_pos w717947 _).ne' hL2.ne', Real.log_pow, Real.log_mul w831488.ne'
      (pow_pos w094430 d).ne', Real.log_mul (pow_pos hF0 d).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, Real.log_pow, w606593, Real.log_mul hF0.ne' (Real.exp_pos _).ne',
    Real.log_exp] at w789674
  push_cast at w789674
  have w826719 : Real.log F ≤ (n : ℝ) ^ 2 := w355891 n
  have w182184 : Real.log w417289 ≤ ((d : ℝ) * n) ^ 2 := by
    have := w355891 (d * n)
    push_cast at this
    exact this
  have w380642 : Real.log (2 * n) ≤ 2 * n := by
    have := w055666 (2 * n)
    push_cast at this
    exact this
  have w667311 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have w987620 : Real.log c0 ≤ 3 * n := by
    rw [w312233, Real.log_mul h2n.ne' (pow_pos two_pos n).ne', Real.log_pow]
    have := mul_le_mul_of_nonneg_left w667311 hnn
    linarith
  obtain ⟨w342685, w477336, qc, w914363, w745872⟩ := w748575 n R d
  set w230289 : ℝ := (w029046 n R d : ℝ) with w050874
  have w425014 : (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) ≤ w230289 := by rw [w050874]; exact_mod_cast w342685
  have w744003 : ((d : ℝ) * n) ≤ w230289 := by rw [w050874]; exact_mod_cast w477336
  have rc : (n : ℝ) ≤ w230289 := by rw [w050874]; exact_mod_cast qc
  have w293067 : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n ^ 2 + d * n ^ 2 : ℝ) ≤ w230289 := by
    rw [w050874]; exact_mod_cast w914363
  have re : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n : ℝ) ≤ w230289 := by rw [w050874]; exact_mod_cast w745872
  have w819175 : 0 ≤ w230289 := Nat.cast_nonneg _
  have hCs : w230289 * (1 + h₁ + w544176) = w230289 + w230289 * h₁ + w230289 * w544176 := by ring
  have w285705 : 0 ≤ w230289 * w544176 := mul_nonneg w819175 w830977
  rw [hV]
  unfold w111614
  rw [← w114902, abs_le]
  constructor
  ·
    set w798693 : ℝ := (d : ℝ) * d + d * (R : ℝ) ^ n with w939143
    have w456038 : -(d * Real.log P + (w508236 - Real.log NT)) ≤
        w798693 * (Real.log F + n * h₁) + d * Real.log F := by linarith
    have w475049 : w798693 * (Real.log F + n * h₁) + d * Real.log F ≤
        (w798693 * n ^ 2 + d * n ^ 2) + (w798693 * n) * h₁ := by
      have e1 : w798693 * Real.log F ≤ w798693 * n ^ 2 := mul_le_mul_of_nonneg_left w826719 (by positivity)
      have e2 : (d : ℝ) * Real.log F ≤ d * n ^ 2 := mul_le_mul_of_nonneg_left w826719 hdn
      have w694113 : w798693 * (Real.log F + n * h₁) = w798693 * Real.log F + (w798693 * n) * h₁ := by ring
      linarith
    have w303567 : (w798693 * n ^ 2 + d * n ^ 2) + (w798693 * n) * h₁ ≤ w230289 + w230289 * h₁ := by
      have w033666 : (w798693 * n) * h₁ ≤ w230289 * h₁ := mul_le_mul_of_nonneg_right re hh
      linarith
    linarith
  ·
    have w456038 : (d : ℝ) * Real.log P + (w508236 - Real.log NT) ≤ ((n : ℝ) * d) * Real.log c0 +
        Real.log w417289 + ((d : ℝ) * n) * (Real.log (2 * n) + h₁) + n * (w544176 / 2) := by linarith
    have e1 : ((n : ℝ) * d) * Real.log c0 ≤ ((n : ℝ) * d) * (3 * n) :=
      mul_le_mul_of_nonneg_left w987620 (mul_nonneg hnn hdn)
    have e2 : ((d : ℝ) * n) * (Real.log (2 * n) + h₁) ≤ ((d : ℝ) * n) * (2 * n + h₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hdn hnn)
    have w694113 : ((n : ℝ) * d) * (3 * n) + ((d : ℝ) * n) ^ 2 + ((d : ℝ) * n) * (2 * n + h₁) =
        (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) + ((d : ℝ) * n) * h₁ := by ring
    have w033666 : ((d : ℝ) * n) * h₁ ≤ w230289 * h₁ := mul_le_mul_of_nonneg_right w744003 hh
    have w574061 : (n : ℝ) * (w544176 / 2) ≤ w230289 * w544176 := by
      have : (n : ℝ) * w544176 ≤ w230289 * w544176 := mul_le_mul_of_nonneg_right rc w830977
      have : (0 : ℝ) ≤ n * w544176 := mul_nonneg hnn w830977
      linarith
    linarith

end w439130.v447140.v804606
