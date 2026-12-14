import P.M54950

open scoped NNReal
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466
open w357961.w080701.v645675 (v272779 w501155)
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)

namespace w503505

theorem w011046 {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem w228978 {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ w349483 t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (w011046 t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 6 ≤ w349483 t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [w349483, pow_succ, div_eq_mul_inv]
    gcongr
  have w694113 : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have w033666 : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have : t⁻¹ ^ 2 ≤ (10⁻¹ ^ 6) ^ 2 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have w574061 : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith

end w503505

open w503505 in
theorem w919686 : w503505 := by
  intro w654594 w482450 w286316 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW w204204 hj hQ w463900 he₁ he₂ w731726 w027689
  obtain ⟨h, w775088, good⟩ := w482450 U hA hW hj hQ w463900 he₁ he₂ w731726 w027689
  obtain ⟨hT, w789970, -, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ v594492 s := (w439130.w181769.w056155 le_rfl).trans hT
  have hl : v594492 s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans w789970
  have w239942 : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (v066965 s) s.lam := w011046 (by linarith) (by linarith)
  have w944431 : (2 : ℝ) ≤ v333875 (v594492 s) := by exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + w124642 (v594492 s) / 2)
  have w262360 : (0 : ℝ) < lo (v066965 s) s.lam := by linarith
  have w762939 : 1 ≤ (v333875 (v594492 s) : ℝ) * lo (v066965 s) s.lam := by nlinarith
  have coe : (((v333875 (v594492 s) * w170394 (v066965 s) s.lam)⁻¹ : ℝ≥0) : ℝ) = ((v333875 (v594492 s) : ℝ) * lo (v066965 s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, w170394, Real.coe_toNNReal _ w262360.le]
  have w713276 : v333875 (v594492 s) * w170394 (v066965 s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, w170394, Real.coe_toNNReal _ w262360.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(v333875 (v594492 s) * w170394 (v066965 s) s.lam)⁻¹ • h,
    (w775088.smul hA (v333875 (v594492 s) * w170394 (v066965 s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ w762939)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := w286316 (𝒮 p) (Q : ℤ) (w654594 hW p) (w204204 p) hj (U.w405995 p)
    have w404670 : v333875 (v594492 s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at w944431
      linarith
    set Z := w512847 p.1 (v272779 (w124642 (v594492 s) + 2)) (fun v => v467792 v • U.x p v) Q
    set b := (𝒮 p).T.w950745 j 1 (v642264 (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : v333875 (v594492 s) • v532100 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q = (v333875 (v594492 s) * w170394 (v066965 s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).v133105 b = (v333875 (v594492 s) * w170394 (v066965 s) s.lam)⁻¹ • (𝒮 p).v133105 ((v333875 (v594492 s) * w170394 (v066965 s) s.lam) • b) := by
      rw [w379801.w460046, smul_smul, inv_mul_cancel₀ w713276, one_smul]
    have d2 : dist ((𝒮 p).v133105 Z) ((𝒮 p).v133105 ((v333875 (v594492 s) * w170394 (v066965 s) s.lam) • b)) ≤
        v333875 (v594492 s) * (3 * lo (v066965 s) s.lam * (w349483 (v594492 s) + (v594492 s)⁻¹ ^ 8)) := by
      rw [← e0, w379801.w739804]
      calc dist Z _ = dist (v333875 (v594492 s) • (v333875 (v594492 s))⁻¹ • Z) (v333875 (v594492 s) • v532100 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ w404670, one_smul]
        _ = v333875 (v594492 s) * dist ((v333875 (v594492 s))⁻¹ • Z) (v532100 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := w903466.v039638 _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := w228978 ht hl
    have w985724 : v066965 s = (v594492 s)⁻¹ ^ 2 := rfl
    rw [← w985724] at key
    rw [v746865.w817772, e1, w903466.v039638, coe]
    have w881442 := dist_triangle (A.w420401 p.1 h) ((𝒮 p).v133105 Z) ((𝒮 p).v133105 ((v333875 (v594492 s) * w170394 (v066965 s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have w428469 : 14 = lo (v066965 s) s.lam * (14 / lo (v066965 s) s.lam) := by field_simp
    have w735590 : (0 : ℝ) < v333875 (v594492 s) := by linarith
    have hsum : dist (A.w420401 p.1 h) ((𝒮 p).v133105 Z) + v333875 (v594492 s) * (3 * lo (v066965 s) s.lam * (w349483 (v594492 s) + (v594492 s)⁻¹ ^ 8)) ≤
        (v333875 (v594492 s) : ℝ) * lo (v066965 s) s.lam * (ε₁ + ε₂ + 7 / 2 * w349483 (v594492 s)) := by
      have hp' : dist (A.w420401 p.1 h) ((𝒮 p).v133105 Z) ≤ v333875 (v594492 s) * (lo (v066965 s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [w428469] at hp'
      have : (v333875 (v594492 s) : ℝ) * lo (v066965 s) s.lam * (14 / lo (v066965 s) s.lam + 3 * (v594492 s)⁻¹ ^ 8) ≤
          (v333875 (v594492 s) : ℝ) * lo (v066965 s) s.lam * (w349483 (v594492 s) / 2) := by gcongr
      nlinarith
    linarith

end w439130.E.w969710
