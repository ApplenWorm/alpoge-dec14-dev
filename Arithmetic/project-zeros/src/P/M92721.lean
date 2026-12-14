module

public import P.M57269

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w535383

set_option maxHeartbeats 800000 in
theorem w534973 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    0 < w214359 R ∧ w214359 R ≤ 1 / 4 ∧ w214359 R ≤ w371869 R ∧ (w231743.x * (1 + Real.exp (R.Z ^ w066321)))⁻¹ ≤ w371869 R ∧ w371869 R ≤ 1 ∧
    1 ≤ R.Z ∧ 1 ≤ R.Z ^ 2 ∧ w231743.w.w809109 * (R.Z + R.Z ^ 2 + 1) ≤ R.Z ^ 20 ∧
    2 * w231743.w.w809109 * (R.Z + R.Z ^ 2 + 1) * Real.log (2 * (R.Z + R.Z ^ 2 + 1) / w214359 R) ≤ 3 / 4 * (w231743.I * w231743.h) ∧
    4 * (w231743.w.w809109 + 1) * (2 * w231743.x ^ (-12 : ℝ) * Real.sqrt (w231743.x * w231743.I) + w231743.x ^ (-12 : ℝ) + 5 * w214359 R) ≤
      w231743.x ^ (-11 : ℝ) * Real.sqrt (w231743.x * w231743.I) * Real.log w231743.x ∧
    1 ≤ (w231743.x ^ 10).toNNReal ∧ ((w231743.x ^ 10).toNNReal : ℝ) ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun w402844 _ w908345 w066321 c B => ⟨64, fun w231743 R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ w231743.x := by linarith
  have hx0 : (0 : ℝ) < w231743.x := by linarith
  have ha := R.w128842
  have w610489 := R.w472339
  have w081952 : (1 : ℝ) ≤ R.Z := by linarith
  have w019127 : (0 : ℝ) < R.Z := by linarith
  have hI1 : (1 : ℝ) ≤ w231743.I := by exact_mod_cast R.I_pos
  have w965683 : 0 ≤ w920300.v384309 R.w120706 R.supp := by
    unfold w920300.v384309
    refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (R.w120706 p).w017880
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have w534937 := R.w064146
  set θ := w920300.v384309 R.w120706 R.supp with hθ
  set E := Real.exp (R.Z ^ w066321) with hE
  have w400209 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hxa : w231743.x ^ (4 * (a + 30)) ≤ R.Z := by
    have hq : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.w639599.one_lt.le)
    have hX : 0 ≤ w231743.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    exact (le_mul_of_one_le_left hX hq).trans R.w357577
  have w825806 : w231743.x ^ 10 ≤ R.Z := by
    refine le_trans ?_ hxa
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have w859824 : w231743.x ≤ R.Z := (le_self_pow₀ hx1 (by norm_num)).trans w825806
  have w922451 : 1 ≤ Real.log w231743.x := by
    have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ w231743.x by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  have w201534 : ∀ M : ℝ, 1 ≤ M → w231743.w.w809109 ^ 10 ≤ M → w231743.w.w809109 ≤ M := by
    intro M hM w754179
    rcases le_or_gt w231743.w.w809109 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans w754179
  have w208064 : w231743.w.w809109 ≤ R.Z := w201534 _ w081952 R.w490487
  have w242979 : w231743.w.w809109 ≤ Real.log w231743.x := w201534 _ w922451 w231743.w370779.w490487
  have hD : 0 < w231743.x * (1 + θ) := mul_pos hx0 (by linarith)
  have hD1 : 1 ≤ w231743.x * (1 + θ) := one_le_mul_of_one_le_of_one_le hx1 (by linarith)
  have w163277 : w371869 R = (w231743.x * (1 + θ))⁻¹ := rfl
  have hdR : w214359 R = min (w371869 R) (w231743.x ^ (-14 : ℝ)) := rfl
  have w226248 : 0 < w371869 R := by rw [w163277]; exact inv_pos.mpr hD
  have w009924 : w371869 R ≤ 1 := by rw [w163277]; exact inv_le_one_of_one_le₀ hD1
  have w504498 : 0 < w231743.x ^ (-14 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have w666438 : 0 < w231743.x ^ (-12 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have w526448 : w231743.x ^ (-14 : ℝ) ≤ w231743.x ^ (-12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have w033468 : w231743.x ^ (-14 : ℝ) ≤ 1 / 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (-14 : ℝ) ≤ -1)).trans ?_
    rw [Real.rpow_neg_one, inv_le_comm₀ hx0 (by norm_num)]
    norm_num
    linarith
  have w428469 : w231743.x ^ (-14 : ℝ) = (w231743.x ^ (14 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, ← Real.rpow_natCast]
    norm_num
  have w206190 : w231743.x ^ (-11 : ℝ) = w231743.x * w231743.x ^ (-12 : ℝ) := by
    rw [show (-11 : ℝ) = 1 + (-12) by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have w644127 : 0 < w214359 R := by rw [hdR]; exact lt_min w226248 w504498
  have w976271 : w214359 R ≤ w231743.x ^ (-14 : ℝ) := by rw [hdR]; exact min_le_right _ _
  have w383472 : w371869 R * w231743.x ^ (-14 : ℝ) ≤ w214359 R := by
    rw [hdR]
    exact le_min (mul_le_of_le_one_right w226248.le (w033468.trans (by norm_num)))
      (mul_le_of_le_one_left w504498.le w009924)
  set S := R.Z + R.Z ^ 2 + 1 with hS
  have hZ2 : R.Z ≤ R.Z ^ 2 := by nlinarith
  have hS1 : 1 ≤ S := by nlinarith
  have hS0 : 0 ≤ S := by linarith
  have w578794 : S ≤ 3 * R.Z ^ 2 := by nlinarith
  refine ⟨w644127, w976271.trans w033468, by rw [hdR]; exact min_le_left _ _, ?_, w009924, w081952,
    one_le_pow₀ w081952, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [w163277]
    exact inv_anti₀ hD (mul_le_mul_of_nonneg_left (by linarith) hx0.le)
  ·
    have w538814 : R.Z ≤ R.Z ^ 17 := le_self_pow₀ w081952 (by norm_num)
    calc w231743.w.w809109 * S ≤ R.Z * S := mul_le_mul_of_nonneg_right w208064 hS0
      _ ≤ R.Z * (3 * R.Z ^ 2) := mul_le_mul_of_nonneg_left w578794 w019127.le
      _ = 3 * R.Z ^ 3 := by ring
      _ ≤ R.Z ^ 17 * R.Z ^ 3 := by
          have : (0 : ℝ) ≤ R.Z ^ 3 := by positivity
          nlinarith
      _ = R.Z ^ 20 := by ring
  ·
    set y := 2 * S / w214359 R with hy
    have hy1 : 1 ≤ y := by
      rw [hy, le_div_iff₀ w644127]
      linarith [w976271.trans w033468]
    have w632419 : 0 ≤ Real.log y := Real.log_nonneg hy1
    have w167360 : y ≤ 2 * S * (w231743.x ^ 14 * (w231743.x * (1 + θ))) := by
      have w646646 : 0 ≤ 2 * S * (w231743.x ^ 14 * (w231743.x * (1 + θ))) := by
        have := hD.le
        positivity
      have key : 2 * S ≤ 2 * S * (w231743.x ^ 14 * (w231743.x * (1 + θ))) * (w371869 R * w231743.x ^ (-14 : ℝ)) := by
        rw [w163277, w428469]
        apply le_of_eq
        field_simp
      rw [hy, div_le_iff₀ w644127]
      exact key.trans (mul_le_mul_of_nonneg_left w383472 w646646)
    have hM : 2 * S * (w231743.x ^ 14 * (w231743.x * (1 + θ))) ≤ 12 * R.Z ^ 17 * E := by
      have h1 : w231743.x ^ 14 ≤ R.Z ^ 14 := pow_le_pow_left₀ hx0.le w859824 14
      have h2 : w231743.x * (1 + θ) ≤ R.Z * (2 * E) :=
        mul_le_mul w859824 (by linarith) (by linarith) w019127.le
      have h3 : w231743.x ^ 14 * (w231743.x * (1 + θ)) ≤ R.Z ^ 14 * (R.Z * (2 * E)) :=
        mul_le_mul h1 h2 hD.le (by positivity)
      have h4 : 0 ≤ w231743.x ^ 14 * (w231743.x * (1 + θ)) := by have := hD.le; positivity
      calc 2 * S * (w231743.x ^ 14 * (w231743.x * (1 + θ))) ≤ 2 * (3 * R.Z ^ 2) * (R.Z ^ 14 * (R.Z * (2 * E))) :=
            mul_le_mul (by linarith) h3 h4 (by positivity)
        _ = 12 * R.Z ^ 17 * E := by ring
    have w289965 : Real.log y ≤ 12 * R.Z ^ 17 + R.Z ^ w066321 := by
      have hy0 : 0 < y := by linarith
      have hP : 0 < 12 * R.Z ^ 17 := by positivity
      calc Real.log y ≤ Real.log (12 * R.Z ^ 17 * E) := Real.log_le_log hy0 (w167360.trans hM)
        _ = Real.log (12 * R.Z ^ 17) + R.Z ^ w066321 := by
            rw [Real.log_mul hP.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ 12 * R.Z ^ 17 + R.Z ^ w066321 := by
            linarith [Real.log_le_sub_one_of_pos hP]
    have hW : Real.log y ≤ 13 * R.Z ^ (w066321 + 17) := by
      have h1 : R.Z ^ 17 ≤ R.Z ^ (w066321 + 17) := pow_le_pow_right₀ w081952 (by omega)
      have h2 : R.Z ^ w066321 ≤ R.Z ^ (w066321 + 17) := pow_le_pow_right₀ w081952 (by omega)
      linarith
    have hP0 : 0 < R.Z ^ (w066321 + 20) := by positivity
    have w745839 : 104 ≤ R.Z ^ 2 := by rw [sq]; nlinarith only [w610489]
    have hh : R.Z ^ (10 * (w908345 + w066321) + 100) ≤ w231743.h := R.w723118
    have w462571 : R.Z ^ (w066321 + 22) ≤ R.Z ^ (10 * (w908345 + w066321) + 100) := pow_le_pow_right₀ w081952 (by omega)
    have w767044 : 0 ≤ w231743.h := le_trans (by positivity) hh
    have w285604 : 0 ≤ S * Real.log y := mul_nonneg hS0 w632419
    calc 2 * w231743.w.w809109 * S * Real.log y = 2 * w231743.w.w809109 * (S * Real.log y) := by ring
      _ ≤ 2 * R.Z * (S * Real.log y) := by nlinarith only [w208064, w285604]
      _ ≤ 2 * R.Z * (3 * R.Z ^ 2 * (13 * R.Z ^ (w066321 + 17))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul w578794 hW w632419 (by positivity)) (by           linarith)
      _ = 78 * R.Z ^ (w066321 + 20) := by ring
      _ ≤ 3 / 4 * (R.Z ^ (w066321 + 20) * R.Z ^ 2) := by nlinarith only [hP0, w745839]
      _ = 3 / 4 * R.Z ^ (w066321 + 22) := by ring
      _ ≤ 3 / 4 * w231743.h := by linarith
      _ ≤ 3 / 4 * (w231743.I * w231743.h) := by nlinarith only [hI1, w767044]
  ·
    set s := Real.sqrt (w231743.x * w231743.I) with hs
    have hs1 : 1 ≤ s := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ s := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hx1 hI1)
    have w232948 : 0 ≤ Real.log w231743.x := by linarith
    have w052978 : 0 ≤ 2 * w231743.x ^ (-12 : ℝ) * s + w231743.x ^ (-12 : ℝ) + 5 * w214359 R := by
      nlinarith only [w644127, w666438, hs1]
    have w816854 : 2 * w231743.x ^ (-12 : ℝ) * s + w231743.x ^ (-12 : ℝ) + 5 * w214359 R ≤ 8 * (w231743.x ^ (-12 : ℝ) * s) := by
      have h1 : w214359 R ≤ w231743.x ^ (-12 : ℝ) := w976271.trans w526448
      have h2 : w231743.x ^ (-12 : ℝ) ≤ w231743.x ^ (-12 : ℝ) * s := le_mul_of_one_le_right w666438.le hs1
      linarith
    have hc : w231743.w.w809109 + 1 ≤ 2 * Real.log w231743.x := by linarith
    have w404670 : 0 ≤ w231743.x ^ (-12 : ℝ) * s * Real.log w231743.x := by
      exact mul_nonneg (mul_nonneg w666438.le (by linarith)) w232948
    calc 4 * (w231743.w.w809109 + 1) * (2 * w231743.x ^ (-12 : ℝ) * s + w231743.x ^ (-12 : ℝ) + 5 * w214359 R)
        ≤ 4 * (2 * Real.log w231743.x) * (2 * w231743.x ^ (-12 : ℝ) * s + w231743.x ^ (-12 : ℝ) + 5 * w214359 R) := by
          nlinarith only [hc, w052978]
      _ ≤ 4 * (2 * Real.log w231743.x) * (8 * (w231743.x ^ (-12 : ℝ) * s)) :=
          mul_le_mul_of_nonneg_left w816854 (by linarith)
      _ = 64 * (w231743.x ^ (-12 : ℝ) * s * Real.log w231743.x) := by ring
      _ ≤ w231743.x * (w231743.x ^ (-12 : ℝ) * s * Real.log w231743.x) := mul_le_mul_of_nonneg_right hx w404670
      _ = w231743.x ^ (-11 : ℝ) * s * Real.log w231743.x := by rw [w206190]; ring
  ·
    calc (1 : ℝ≥0) = Real.toNNReal 1 := Real.toNNReal_one.symm
      _ ≤ (w231743.x ^ 10).toNNReal := Real.toNNReal_le_toNNReal (one_le_pow₀ hx1)
  ·
    rw [Real.coe_toNNReal _ (by positivity)]
    exact w825806

end w535383

end w920300
