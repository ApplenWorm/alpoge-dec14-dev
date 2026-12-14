import P.M10391
import P.M13979

section

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140 MvPolynomial

theorem w187646 {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    Real.log ((d : ℝ) * L * (L + 1) ^ d) ≤ 2 * d * (1 + Real.log L) := by
  have w372449 : (0 : ℝ) < d := by exact_mod_cast hd
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w445726 : 0 < L := by linarith
  have w157310 : 0 < L + 1 := by linarith
  have w341834 : 0 ≤ Real.log L := Real.log_nonneg hL
  have w714531 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos w372449
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have w594416 : Real.log (L + 1) ≤ 1 + Real.log L := by
    have h2 : L + 1 ≤ 2 * L := by linarith
    have := Real.log_le_log w157310 h2
    rw [Real.log_mul two_ne_zero w445726.ne'] at this
    linarith
  rw [Real.log_mul (mul_pos w372449 w445726).ne' (pow_ne_zero _ w157310.ne'),
    Real.log_mul w372449.ne' w445726.ne', Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left w594416 w372449.le, mul_le_mul_of_nonneg_right w110546 w341834]

theorem w046792 (x : ℤ) {y : ℤ} (hy : 0 < y) :
    ∃ x' y' : ℤ, 0 < y' ∧ y' ≤ y ∧ IsCoprime x' y' ∧ (x : ℝ) / y = x' / y' := by
  obtain ⟨g, x', y', hg0, w734129, hx, hy'⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right x
      hy.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have w782155 : 0 < y' := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨x', y', w782155, ?_, Int.isCoprime_iff_gcd_eq_one.mpr w734129, ?_⟩
  · nlinarith
  · have w939040 : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hyR : (y' : ℝ) ≠ 0 := by     exact_mod_cast w782155.ne'
    rw [hx, hy']
    push_cast
    field_simp

theorem w616865 {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e ≤ Real.log B) :
    y ^ e ≤ B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_le_exp.mpr h

theorem w631060 {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem w958552 {d t : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (w418967 : 3 ≤ d → ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → IsCoprime x y → |α - x / y| ≤ 1 →
        C * (1 + Real.log (v804937 f)) ≤ Real.log y →
        (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d) < |α - x /
            y|) :
    w901609 d (1 / ((t : ℝ) + 1)) (((d : ℝ) + 4) * (C + 8 * ((d : ℝ) + 2) * ((t : ℝ) + 1))) := by
  intro f hfd hirr α hα x y hy w463900
  have w439650 : (0 : ℝ) < y := by exact_mod_cast hy
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hF0 : w206100 (w965034.w946152 d f) x y ≠ 0 :=
      w965034.w069626 hfd hd hirr x y hy.ne'
  have w831488 : 1 ≤ v804937 f := by
    rw [← w965034.w909631 d f]
    apply w965034.w981920
    intro h
    apply hF0
    rw [h]
    simp [w206100]
  have w341834 : 0 ≤ Real.log (v804937 f) := Real.log_nonneg w831488
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set w829584 := 1 + Real.log (v804937 f) with w364312
  have w445670 : 1 ≤ w829584 := by linarith
  set T : ℝ := (t : ℝ) + 1 with hT
  have w857782 : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  set e : ℝ := 1 / T with he
  have he0 : 0 < e := by positivity
  have w251178 : e * T = 1 := by
    rw [he]
    field_simp
  have w686387 : 0 ≤ C * w829584 := mul_nonneg hC (by linarith)
  have w619423 : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * w829584 ≤ Real.log y := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 4) w686387]
  have w681325 : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * w829584 ≤ e * Real.log y := by
    have := mul_le_mul_of_nonneg_left w619423 he0.le
    calc 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * w829584
        = e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * w829584) := by
          rw [show e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * w829584) =
            8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * w829584 * (e * T) by ring, w251178, mul_one]
      _ ≤ e * Real.log y := this
  have w289965 : 0 ≤ Real.log y := Real.log_nonneg hy1
  by_cases h1 : 1 < |α - x / y|
  · exact lt_of_le_of_lt (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)) h1
  push_neg at h1
  have w541066 : 0 < (d : ℝ) * v804937 f * (v804937 f + 1) ^ d := by
    have : (0 : ℝ) < v804937 f + 1 := by linarith
    have : (0 : ℝ) < v804937 f := by linarith
    have : (0 : ℝ) < d := by linarith
    positivity
  have w913212 : Real.log ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d) ≤ 2 * d * w829584 :=
    w187646 (by omega) w831488
  obtain ⟨x', y', w782155, w852334, w734129, heq⟩ := w046792 x hy
  have w140071 : (0 : ℝ) < y' := by exact_mod_cast w782155
  have w268044 : (1 : ℝ) ≤ y' := by exact_mod_cast w782155
  have w944838 : Real.log y' ≤ Real.log y := Real.log_le_log w140071 (by exact_mod_cast w852334)
  have w097064 : 0 ≤ Real.log y' := Real.log_nonneg w268044
  rw [heq] at h1 ⊢
  by_cases w869464 : 3 ≤ d ∧ C * w829584 ≤ Real.log y'
  · have hR := w418967 w869464.1 f hfd hirr α hα x' y' w782155 w734129 h1 w869464.2
    refine lt_of_le_of_lt ?_ hR
    have w633376 : 0 < (y' : ℝ) ^ (-(2 + 11 / (12 * T))) / ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d) := by
      positivity
    apply w616865 w439650 w633376
    rw [Real.log_div (Real.rpow_pos_of_pos w140071 _).ne' w541066.ne', Real.log_rpow w140071]
    have w206190 : 11 / (12 * T) = 11 / 12 * e := by
      rw [he]
      field_simp
    rw [w206190]
    have hK' : Real.log ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d) ≤ e * Real.log y / 12 := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 + 3 * d + 8) (by linarith : (0 :
          ℝ) ≤ w829584)]
    linarith [mul_le_mul_of_nonneg_left w944838 (by positivity : (0 : ℝ) ≤ 2 + 11 / 12 * e)]
  · have hL := w264667 hfd hd hirr hα w782155 h1
    refine lt_of_lt_of_le ?_ hL
    have w633376 : 0 < 1 / ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d * (y' : ℝ) ^ d) := by positivity
    apply w631060 w439650 w633376
    rw [one_div, Real.log_inv, Real.log_mul w541066.ne' (pow_pos w140071 d).ne', Real.log_pow]
    by_cases w999239 : 3 ≤ d
    · have hlt : Real.log y' < C * w829584 := by
        by_contra hc
        exact w869464 ⟨w999239, not_lt.mp hc⟩
      have w579870 : (0 : ℝ) < d := by linarith
      have hA : (d : ℝ) * Real.log y' < d * (C * w829584) := mul_lt_mul_of_pos_left hlt w579870
      have hB : (d : ℝ) * (C * w829584) + 2 * d * w829584 ≤ 2 * Real.log y := by
        have hP : 0 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T - 2 * d := by
          have w306891 : 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * 1 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T
              :=
            mul_le_mul_of_nonneg_left w857782 (by positivity)
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 14) (sq_nonneg (d : ℝ))]
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 8) w686387,
          mul_nonneg hP (by linarith : (0 : ℝ) ≤ w829584)]
      have w618245 : 0 ≤ e * Real.log y := mul_nonneg he0.le w289965
      linarith
    · have w469865 : d = 2 := by omega
      subst w469865
      have hA : (((2 : ℕ) : ℝ))   * Real.log y' ≤ 2 * Real.log y := by
        push_cast
        linarith
      push_cast at w681325 w913212 hA ⊢
      linarith

theorem w546622 {adm : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hC : w110591 adm C)
    {d t : ℕ} (hK : adm (w591814 d t) d (2 + 5 / (6 * ((t : ℝ) + 1))))
    (hd : 3 ≤ d) {f : Polynomial ℤ} (hfd : f.natDegree = d) (hirr : Irreducible (f.map
        (Int.castRingHom ℚ)))
    {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y : ℤ} (hy : 0 < y) (hxy : IsCoprime x y) (h1 : |α -
        x / y| ≤ 1)
    (hY : (C (w591814 d t) d (w149115 t) : ℝ) * (1 + Real.log (v804937 f)) ≤ Real.log y) :
    (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d) < |α - x / y|
        := by
  have w439650 : (0 : ℝ) < y := by exact_mod_cast hy
  have w038255 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have w999239 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have w168702 : 1 / (((w149115 t : ℕ) : ℝ) + 1) = 1 / (12 * ((t : ℝ) + 1)) := by
    rw [show ((w149115 t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold w149115; push_cast; ring]
  have w263766 : 1 / (12 * ((t : ℝ) + 1)) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have w640892 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have w777486 : 1 / (((w149115 t : ℕ) : ℝ) + 1) ≤ (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) := by
    rw [w168702]
    linarith
  have hsum : (2 + 5 / (6 * ((t : ℝ) + 1))) + 1 / (((w149115 t : ℕ) : ℝ) + 1) =
      2 + 11 / (12 * ((t : ℝ) + 1)) := by
    rw [w168702]
    field_simp
    ring
  have hn : 2 ≤ w591814 d t := by
    unfold w591814
    omega
  have hF0 : w206100 (w965034.w946152 d f) x y ≠ 0 :=
      w965034.w069626 hfd (by omega) hirr x y
      hy.ne'
  have w831488 : 1 ≤ v804937 f := by
    rw [← w965034.w909631 d f]
    apply w965034.w981920
    intro h
    apply hF0
    rw [h]
    simp [w206100]
  have hM : (y : ℝ) ≤ w696871 x y := by
    unfold w696871
    rw [abs_of_pos w439650]
    exact le_max_right _ _
  have hMp : 0 < w696871 x y := lt_of_lt_of_le w439650 hM
  have w500537 : (C (w591814 d t) d (w149115 t) : ℝ) * (1 + Real.log (w859874 (w965034.w946152
      d f))) ≤
      Real.log (w696871 x y) := by
    rw [w965034.w909631]
    exact hY.trans (Real.log_le_log w439650 hM)
  have w800715 := hC (w591814 d t) d (w149115 t) hn hd _ hK w777486 (w965034.w946152 d f)
    ⟨w965034.w797842 hfd.le,
        w965034.w241449 hfd hirr⟩ x y hxy hF0 w500537
  set E : ℝ := (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 1 / (((w149115 t : ℕ) : ℝ) + 1) with w730890
  have w076856 : 0 ≤ E := by
    rw [w730890]
    linarith
  have w608906 : (0 : ℝ) < |((w206100 (w965034.w946152 d f) x y : ℤ) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hF0
  have w269173 : w696871 x y ^ E < |((w206100 (w965034.w946152 d f) x y : ℤ) : ℝ)| := by
    rw [Real.rpow_def_of_pos hMp, ← Real.exp_log w608906]
    apply Real.exp_lt_exp.mpr
    linarith [w800715]
  have w726112 : (y : ℝ) ^ E < |((w206100 (w965034.w946152 d f) x y : ℤ) : ℝ)| :=
    lt_of_le_of_lt (Real.rpow_le_rpow w439650.le hM w076856) w269173
  have w974735 := w607951 hfd (by omega) hirr hα hy h1
  have hsplit : (y : ℝ) ^ E = (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add w439650, ← hsum, w730890]
    congr 1
    ring
  have w372449 : (0 : ℝ) < d := by linarith
  have w541066 : 0 < (d : ℝ) * v804937 f * (v804937 f + 1) ^ d := by
    have : (0 : ℝ) < v804937 f + 1 := by linarith
    have : (0 : ℝ) < v804937 f := by linarith
    positivity
  rw [div_lt_iff₀ w541066]
  have w137697 : (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) <
      (y : ℝ) ^ d * (d * v804937 f * (v804937 f + 1) ^ d * |α - x / y|) := by
    rw [← hsplit]
    exact lt_of_lt_of_le w726112 w974735
  have := lt_of_mul_lt_mul_left w137697 (pow_nonneg w439650.le d)
  linarith


theorem w015259 {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : w433496 (w591814 d t) d (2 + 5 / (6 * ((t : ℝ) +
    1))) := by
  unfold w433496
  have w857782 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have w404670 : (t : ℝ) + 1 ≠ 0 := by linarith
  have w522544 : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have w084656 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at w522544 w084656 ⊢
  have w336326 : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have w190203 : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have w978027 : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have w429335 : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [w429335, le_div_iff₀ (by positivity)]
    nlinarith
  have w354342 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have w441559 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have w944736 : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have w527694 : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) :=
          pow_le_pow_left₀ w190203 w354342 _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [w944736]; linarith)
      _ ≤ 1 / 2 := w441559
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : w591814 d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold w591814
    ring
  have hpn : (1 - x) ^ w591814 d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ w591814 d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one w190203 (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg w190203 _) w527694 _
  have w110546 : (d : ℝ) * (1 - x) ^ w591814 d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ w591814 d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ w591814 d t * (1 - x) ^ w591814 d t)
      = ((2 + δ) ^ 2) ^ w591814 d t * ((d : ℝ) * (1 - x) ^ w591814 d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ w591814 d t * 1 := mul_le_mul_of_nonneg_left w110546 (by positivity)
    _ = ((2 + δ) ^ 2) ^ w591814 d t := mul_one _

theorem w730895 : w829334 := by
  intro C hC d t hd
  have h := w958552 (t := t) hd (C := (C (w591814 d t) d (w149115 t) : ℝ)) (Nat.cast_nonneg
      _)
    (fun w999239 _ hfd hirr _ hα _ _ hy hxy h1 hY =>
      w546622 (adm := w433496) hC (w015259 (by omega) t) w999239 hfd hirr hα hy hxy h1 hY)
  unfold w246411
  push_cast
  exact h

end w403962.w926509
