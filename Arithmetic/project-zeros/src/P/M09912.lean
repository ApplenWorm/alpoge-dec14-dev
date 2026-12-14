module

public import P.M10533

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology Set

theorem w831207 {σ : ℝ} (hσ : 0 < σ) :
    ∫ u in Ioi (0 : ℝ), rexp (-(σ * u)) = 1 / σ := by
  have h := integral_exp_mul_Ioi (neg_neg_of_pos hσ) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at h
  rw [h, neg_div_neg_eq]

theorem w827758 {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun u : ℝ => rexp (-(σ * u))) (Ioi 0) := by
  simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 hσ

theorem w798613 {b : ℝ} (hb : 0 ≤ b) :
    ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (w507377 0 u * rexp (-u)) =
      4 * rexp (-(1 * b)) / 1 ^ 2 - 12 * rexp (-(2 * b)) / 2 ^ 2 +
        12 * rexp (-(3 * b)) / 3 ^ 2 - 4 * rexp (-(4 * b)) / 4 ^ 2 := by
  have hI : ∀ σ : ℝ, 0 < σ →
      Integrable (fun t => max (t - b) 0 * rexp (-(σ * t))) (volume.restrict (Ioi 0)) :=
    fun σ hσ => w113657 hb hσ
  have hc : ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (w507377 0 u * rexp (-u)) =
      ∫ u in Ioi (0 : ℝ), (4 * (max (u - b) 0 * rexp (-(1 * u))) -
        12 * (max (u - b) 0 * rexp (-(2 * u))) + 12 * (max (u - b) 0 * rexp (-(3 * u))) -
        4 * (max (u - b) 0 * rexp (-(4 * u)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [w531286 (le_of_lt hu)]
    ring
  rw [hc, integral_sub, integral_add, integral_sub]
  · simp only [integral_const_mul, w795035 hb (by norm_num : (0 : ℝ) < 1),
      w795035 hb (by norm_num : (0 : ℝ) < 2),
      w795035 hb (by norm_num : (0 : ℝ) < 3),
      w795035 hb (by norm_num : (0 : ℝ) < 4)]
    ring
  all_goals first
    | exact (hI _ (by norm_num)).const_mul _
    | exact ((hI _ (by norm_num)).const_mul _).sub ((hI _ (by norm_num)).const_mul _)
    | exact (((hI _ (by norm_num)).const_mul _).sub ((hI _ (by norm_num)).const_mul _)).add
        ((hI _ (by norm_num)).const_mul _)

theorem w433058 :
    IntegrableOn (fun u => w507377 0 u * rexp (-u)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), w507377 0 u * rexp (-u) = 1 := by
  have hE : ∀ σ : ℝ, 0 < σ → Integrable (fun u : ℝ => rexp (-(σ * u))) (volume.restrict (Ioi 0)) :=
    fun σ hσ => w827758 hσ
  have hsum : Integrable (fun u : ℝ => 4 * rexp (-(1 * u)) - 12 * rexp (-(2 * u)) +
      12 * rexp (-(3 * u)) - 4 * rexp (-(4 * u))) (volume.restrict (Ioi 0)) :=
    ((((hE 1 (by norm_num)).const_mul 4).sub ((hE 2 (by norm_num)).const_mul 12)).add
      ((hE 3 (by norm_num)).const_mul 12)).sub ((hE 4 (by norm_num)).const_mul 4)
  have heq : Set.EqOn (fun u : ℝ => 4 * rexp (-(1 * u)) - 12 * rexp (-(2 * u)) +
      12 * rexp (-(3 * u)) - 4 * rexp (-(4 * u))) (fun u => w507377 0 u * rexp (-u)) (Ioi 0) :=
    fun u hu => (w531286 (le_of_lt hu)).symm
  refine ⟨IntegrableOn.congr_fun hsum heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_sub, integral_add, integral_sub]
  · simp only [integral_const_mul, w831207 (by norm_num : (0 : ℝ) < 1),
      w831207 (by norm_num : (0 : ℝ) < 2),
      w831207 (by norm_num : (0 : ℝ) < 3),
      w831207 (by norm_num : (0 : ℝ) < 4)]
    norm_num
  all_goals first
    | exact (hE _ (by norm_num)).const_mul _
    | exact ((hE _ (by norm_num)).const_mul _).sub ((hE _ (by norm_num)).const_mul _)
    | exact (((hE _ (by norm_num)).const_mul _).sub ((hE _ (by norm_num)).const_mul _)).add
        ((hE _ (by norm_num)).const_mul _)

theorem w801695 (b : ℝ) :
    IntegrableOn (fun u => max (u - b) 0 * (w507377 0 u * rexp (-u))) (Ioi 0) := by
  have hc := w558264 0
  refine (((w379520 one_pos).const_mul 4).add
    ((w827758 one_pos).const_mul (4 * |b|))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨h0, h4⟩ := w372173 0 u
  have he := Real.exp_pos (-u)
  have hm : max (u - b) 0 ≤ u + |b| := max_le (by linarith [neg_abs_le b])
    (by linarith [abs_nonneg b, show (0 : ℝ) < u from hu])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (mul_nonneg h0 he.le))]
  simp only [Pi.add_apply, one_mul]
  calc max (u - b) 0 * (w507377 0 u * rexp (-u)) ≤ (u + |b|) * (4 * rexp (-u)) :=
        mul_le_mul hm (mul_le_mul_of_nonneg_right h4 he.le) (by positivity)
          (by linarith [le_of_lt (show (0 : ℝ) < u from hu), abs_nonneg b])
    _ = 4 * (u * rexp (-u)) + 4 * |b| * rexp (-u) := by ring

theorem w959311 (b : ℝ) :
    w873176 (rexp (-b)) =
      ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (w507377 0 u * rexp (-u)) := by
  have e1 : rexp (-(1 * b)) = rexp (-b) ^ 1 := by exact_mod_cast w984127 1 b
  have e2 : rexp (-(2 * b)) = rexp (-b) ^ 2 := by exact_mod_cast w984127 2 b
  have w694113 : rexp (-(3 * b)) = rexp (-b) ^ 3 := by exact_mod_cast w984127 3 b
  have w033666 : rexp (-(4 * b)) = rexp (-b) ^ 4 := by exact_mod_cast w984127 4 b
  rcases le_or_gt 0 b with hb | hb
  · rw [w798613 hb, w150666
      (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)), e1, e2, w694113, w033666]
    ring
  · obtain ⟨hwi, hw⟩ := w433058
    have h0 := w798613 (le_refl (0 : ℝ))
    have hc : ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (w507377 0 u * rexp (-u)) =
        ∫ u in Ioi (0 : ℝ), (max (u - 0) 0 * (w507377 0 u * rexp (-u)) +
          (-b) * (w507377 0 u * rexp (-u))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu' : (0 : ℝ) < u := hu
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    rw [hc, integral_add (w801695 0) (hwi.const_mul _),
      integral_const_mul, hw, h0, w274622
      (Real.one_le_exp (by linarith)), Real.log_exp]
    norm_num

end w883580
