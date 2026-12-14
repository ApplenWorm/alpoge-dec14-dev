import Mathlib
import P.M33870
import P.M00242

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma w924674 (c : ℝ) (hc : 0 < c) (b : ℝ) (hb : 0 ≤ b) (u : ℝ)
    (hu : 1 ≤ u) :
    u ^ b * Real.exp (-c * u) ≤
      Real.exp ((|Real.log (2 / c)| + 2) * (b + 1) ^ (3 / 2 : ℝ)) * Real.exp (-(c / 2) * u) := by
  have hu0 : 0 < u := by linarith
  have hb1 : 0 < b + 1 := by linarith
  obtain ⟨M, w357003⟩ : ∃ M : ℝ, M = 2 * (b + 1) / c := ⟨_, rfl⟩
  have hM : 0 < M := by rw [w357003]; positivity
  have h1 : Real.log u ≤ u / M + Real.log M := by
    have := Real.log_le_sub_one_of_pos (div_pos hu0 hM)
    rw [Real.log_div hu0.ne' hM.ne'] at this
    linarith
  have h2 : b * (u / M) ≤ c / 2 * u := by
    have e : u / M = c * u / (2 * (b + 1)) := by
      rw [w357003]; field_simp
    rw [e, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hc hu0]
  have hs0 : 0 ≤ (b + 1) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hb1.le _
  have h3 : Real.log M ≤ |Real.log (2 / c)| + 2 * (b + 1) ^ (1 / 2 : ℝ) := by
    have e : Real.log M = Real.log (2 / c) + Real.log (b + 1) := by
      rw [w357003, mul_div_right_comm, Real.log_mul (by positivity) hb1.ne']
    have h := Real.log_le_rpow_div hb1.le (by norm_num : (0:ℝ) < 1 / 2)
    rw [div_div_eq_mul_div, div_one] at h
    rw [e]
    linarith [le_abs_self (Real.log (2 / c))]
  have h32 : (b + 1) ^ (3 / 2 : ℝ) = (b + 1) * (b + 1) ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb1, Real.rpow_one]
  have w174121 : b + 1 ≤ (b + 1) ^ (3 / 2 : ℝ) := by
    calc b + 1 = (b + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (b + 1) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hL : 0 ≤ |Real.log (2 / c)| := abs_nonneg _
  have h4 : b * Real.log u ≤ c / 2 * u + (|Real.log (2 / c)| + 2) * (b + 1) ^ (3 / 2 : ℝ) := by
    have w674330 : b * Real.log u ≤ b * (u / M) + b * Real.log M := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left h1 hb
    have w399631 : b * Real.log M ≤ (b + 1) * (|Real.log (2 / c)| + 2 * (b + 1) ^ (1 / 2 : ℝ)) := by
      calc b * Real.log M ≤ b * (|Real.log (2 / c)| + 2 * (b + 1) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 hb
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have w514551 : (b + 1) * |Real.log (2 / c)| ≤ (b + 1) ^ (3 / 2 : ℝ) * |Real.log (2 / c)| :=
      mul_le_mul_of_nonneg_right w174121 hL
    nlinarith
  rw [Real.rpow_def_of_pos hu0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith

private lemma w077070 (c : ℝ) (hc : 0 < c) (C a : ℝ) (Φ : ℝ → ℝ)
    (hΦ : ∀ t : ℝ, 1 < t → 0 ≤ Φ t ∧ Φ t ≤ C * (t ^ a * Real.exp (-c * t))) (hC : 0 ≤ C) :
    ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi (1 : ℝ)).indicator Φ t ≤
      C * Real.exp ((|Real.log (2 / c)| + 2) * (max a 0 + 1) ^ (3 / 2 : ℝ)) *
        ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(c / 2) * t) := by
  have hI : Set.Ioi (0 : ℝ) ∩ Set.Ioi 1 = Set.Ioi 1 :=
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi, hI,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono_of_nonneg ?_
    ((exp_neg_integrableOn_Ioi 1 (half_pos hc)).const_mul _) ?_
  · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht => by simpa using (hΦ t ht).1)
  · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    have ht' : (1 : ℝ) < t := ht
    have key := w924674 c hc (max a 0) (le_max_right _ _) t ht'.le
    have h2 : t ^ a ≤ t ^ max a 0 := Real.rpow_le_rpow_of_exponent_le ht'.le (le_max_left _ _)
    calc Φ t ≤ C * (t ^ a * Real.exp (-c * t)) := (hΦ t ht').2
      _ ≤ C * (t ^ max a 0 * Real.exp (-c * t)) := by gcongr
      _ ≤ C * (Real.exp ((|Real.log (2 / c)| + 2) * (max a 0 + 1) ^ (3 / 2 : ℝ)) *
            Real.exp (-(c / 2) * t)) := by gcongr
      _ = _ := by ring

private lemma w673580 (x m : ℝ) (hx : 0 ≤ x) (hm : 0 ≤ m) :
    (x + m) ^ (3 / 2 : ℝ) ≤ 4 * (x ^ (3 / 2 : ℝ) + m ^ (3 / 2 : ℝ)) := by
  have h4 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by rw [Real.rpow_two]; norm_num
  have hxp := Real.rpow_nonneg hx (3 / 2 : ℝ)
  have hmp := Real.rpow_nonneg hm (3 / 2 : ℝ)
  rcases le_total x m with h | h
  · calc (x + m) ^ (3 / 2 : ℝ) ≤ (2 * m) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = 2 ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hm
      _ ≤ 4 * m ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right h4 hmp
      _ ≤ _ := by linarith
  · calc (x + m) ^ (3 / 2 : ℝ) ≤ (2 * x) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = 2 ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hx
      _ ≤ 4 * x ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right h4 hxp
      _ ≤ _ := by linarith

theorem v318901.w896926 (P : WeakFEPair ℂ)
    (hf : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t))
    (hg : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t)) :
    ∃ C : ℝ, ∀ z : ℂ, ‖P.Λ₀ z‖ ≤ C * Real.exp (C * ‖z‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := hf
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := hg
  have hC₁ : 0 ≤ C₁ := by
    have h := h₁ 1 le_rfl
    have h0 := norm_nonneg (P.f 1 - P.f₀)
    have he := Real.exp_pos (-c₁ * 1)
    nlinarith
  have hC₂ : 0 ≤ C₂ := by
    have h := h₂ 1 le_rfl
    have h0 := norm_nonneg (P.g 1 - P.g₀)
    have he := Real.exp_pos (-c₂ * 1)
    nlinarith
  have w203289 : P.f_modif 1 = 0 := by simp [WeakFEPair.f_modif]
  have w417284 : P.g_modif 1 = 0 := by simp [WeakFEPair.g_modif]
  have hF : ∀ t : ℝ, 1 ≤ t → ‖P.f_modif t‖ ≤ C₁ * Real.exp (-c₁ * t) := by
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    · have e : P.f_modif t = P.f t - P.f₀ := by
        simp [WeakFEPair.f_modif, Set.mem_Ioi.mpr ht, Set.notMem_Ioo_of_ge ht.le]
      rw [e]; exact h₁ t ht.le
    · subst ht; rw [w203289, norm_zero]; exact mul_nonneg hC₁ (Real.exp_pos _).le
  have hG : ∀ t : ℝ, 1 ≤ t → ‖P.g_modif t‖ ≤ C₂ * Real.exp (-c₂ * t) := by
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    · have e : P.g_modif t = P.g t - P.g₀ := by
        simp [WeakFEPair.g_modif, Set.mem_Ioi.mpr ht, Set.notMem_Ioo_of_ge ht.le]
      rw [e]; exact h₂ t ht.le
    · subst ht; rw [w417284, norm_zero]; exact mul_nonneg hC₂ (Real.exp_pos _).le
  obtain ⟨I₁, w984044⟩ : ∃ I : ℝ, I = ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(c₁ / 2) * t) := ⟨_, rfl⟩
  obtain ⟨I₂, w798848⟩ : ∃ I : ℝ, I = ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(c₂ / 2) * t) := ⟨_, rfl⟩
  have hI₁ : 0 ≤ I₁ := by
    rw [w984044]; exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi
      (fun t _ => (Real.exp_pos _).le)
  have hI₂ : 0 ≤ I₂ := by
    rw [w798848]; exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi
      (fun t _ => (Real.exp_pos _).le)
  obtain ⟨D₁, w754178⟩ : ∃ D : ℝ, D = |Real.log (2 / c₁)| + 2 := ⟨_, rfl⟩
  obtain ⟨D₂, w747462⟩ : ∃ D : ℝ, D = |Real.log (2 / c₂)| + 2 := ⟨_, rfl⟩
  have w731726 : 0 ≤ D₁ := by rw [w754178]; positivity
  have w027689 : 0 ≤ D₂ := by rw [w747462]; positivity
  have hA₂ : 0 ≤ ‖P.ε‖ * C₂ := mul_nonneg (norm_nonneg _) hC₂
  obtain ⟨A, w948971⟩ : ∃ A : ℝ, A = C₁ * I₁ + ‖P.ε‖ * C₂ * I₂ := ⟨_, rfl⟩
  have hA : 0 ≤ A := by rw [w948971]; positivity
  obtain ⟨m, w358442⟩ : ∃ m : ℝ, m = P.k + 1 := ⟨_, rfl⟩
  have hm : 0 ≤ m := by rw [w358442]; linarith [P.hk]
  refine ⟨max (A * Real.exp (4 * (D₁ + D₂) * m ^ (3 / 2 : ℝ))) (4 * (D₁ + D₂)), fun z => ?_⟩
  obtain ⟨φ, w121837⟩ : ∃ φ : ℝ → ℝ, φ = fun t : ℝ => ‖(t : ℂ) ^ (z - 1) • P.f_modif t‖ := ⟨_, rfl⟩
  have hφ : ∀ t : ℝ, 0 < t → φ t = t ^ (z.re - 1) * ‖P.f_modif t‖ := by
    intro t ht
    rw [w121837]; dsimp only
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  have hnorm : ‖P.Λ₀ z‖ ≤ ∫ t in Set.Ioi (0 : ℝ), φ t := by
    rw [w121837]
    exact MeasureTheory.norm_integral_le_integral_norm _
  obtain ⟨Φ, w149044⟩ : ∃ Φ : ℝ → ℝ, Φ = fun x => (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) •
      (Set.Ioc (0 : ℝ) 1).indicator φ (x ^ (-1 : ℝ)) := ⟨_, rfl⟩
  have hsub : ∫ t in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) 1).indicator φ t =
      ∫ x in Set.Ioi (0 : ℝ), Φ x := by
    rw [w149044]; exact (integral_comp_rpow_Ioi _ (by norm_num)).symm
  have w609280 : ∀ x : ℝ, 1 < x → Φ x = ‖P.ε‖ * x ^ (P.k - z.re - 1) * ‖P.g_modif x‖ := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hmem : x⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.2 hx0, inv_le_one_of_one_le₀ hx.le⟩
    have hFE := P.hf_modif_FE x hx0
    rw [one_div] at hFE
    rw [w149044]; dsimp only
    rw [smul_eq_mul, Real.rpow_neg_one, Set.indicator_of_mem hmem, hφ _ (inv_pos.2 hx0), hFE,
      norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),
      abs_neg, abs_one, one_mul]
    have e : x ^ ((-1 : ℝ) - 1) * x⁻¹ ^ (z.re - 1) * x ^ P.k = x ^ (P.k - z.re - 1) := by
      simp only [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos (inv_pos.2 hx0), Real.log_inv,
        ← Real.exp_add]
      congr 1; ring
    rw [← e]; ring
  have w076390 : ∫ x in Set.Ioi (0 : ℝ), Φ x =
      ∫ x in Set.Ioi (0 : ℝ), (Set.Ioi (1 : ℝ)).indicator Φ x := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    by_cases h : 1 < x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioi (1 : ℝ) from h)]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi (1 : ℝ) from h), w149044]
      dsimp only
      rw [Real.rpow_neg_one]
      rcases (not_lt.1 h).lt_or_eq with h' | h'
      · have : 1 < x⁻¹ := (one_lt_inv₀ hx0).2 h'
        rw [Set.indicator_of_notMem (fun hm => absurd hm.2 (not_le.2 this)), smul_zero]
      · subst h'
        rw [inv_one, Set.indicator_of_mem (show (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 from ⟨one_pos, le_rfl⟩),
          hφ 1 one_pos, w203289, norm_zero, mul_zero, smul_zero]
  have hA1 := w077070 c₁ hc₁ C₁ (z.re - 1) φ (fun t ht =>
    ⟨by rw [w121837]; exact norm_nonneg _, by
      rw [hφ t (by linarith)]
      calc t ^ (z.re - 1) * ‖P.f_modif t‖ ≤ t ^ (z.re - 1) * (C₁ * Real.exp (-c₁ * t)) :=
            mul_le_mul_of_nonneg_left (hF t ht.le) (Real.rpow_nonneg (by linarith) _)
        _ = C₁ * (t ^ (z.re - 1) * Real.exp (-c₁ * t)) := by ring⟩) hC₁
  have hB1 := w077070 c₂ hc₂ (‖P.ε‖ * C₂) (P.k - z.re - 1) Φ (fun x hx => by
      have hx0 : 0 < x := by linarith
      rw [w609280 x hx]
      refine ⟨mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx0.le _)) (norm_nonneg _), ?_⟩
      calc ‖P.ε‖ * x ^ (P.k - z.re - 1) * ‖P.g_modif x‖ ≤
            ‖P.ε‖ * x ^ (P.k - z.re - 1) * (C₂ * Real.exp (-c₂ * x)) :=
            mul_le_mul_of_nonneg_left (hG x hx.le)
              (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx0.le _))
        _ = ‖P.ε‖ * C₂ * (x ^ (P.k - z.re - 1) * Real.exp (-c₂ * x)) := by ring) hA₂
  rw [← w984044, ← w754178] at hA1
  rw [← w798848, ← w747462] at hB1
  have w137697 : ∫ t in Set.Ioi (0 : ℝ), φ t ≤
      C₁ * Real.exp (D₁ * (max (z.re - 1) 0 + 1) ^ (3 / 2 : ℝ)) * I₁ +
      ‖P.ε‖ * C₂ * Real.exp (D₂ * (max (P.k - z.re - 1) 0 + 1) ^ (3 / 2 : ℝ)) * I₂ := by
    by_cases hint : MeasureTheory.IntegrableOn φ (Set.Ioi 0)
    · have hsplit : ∫ t in Set.Ioi (0 : ℝ), φ t =
          (∫ t in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) 1).indicator φ t) +
            ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi (1 : ℝ)).indicator φ t := by
        refine Eq.trans ?_ (MeasureTheory.integral_add (hint.indicator measurableSet_Ioc)
          (hint.indicator measurableSet_Ioi))
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        have w846707 : (0 : ℝ) < t := ht
        rcases le_or_gt t 1 with h | h
        · rw [Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) 1 from ⟨w846707, h⟩),
            Set.indicator_of_notMem (show t ∉ Set.Ioi (1 : ℝ) from not_lt.2 h), add_zero]
        · rw [Set.indicator_of_notMem (show t ∉ Set.Ioc (0 : ℝ) 1 from
              fun hm => absurd hm.2 (not_le.2 h)),
            Set.indicator_of_mem (show t ∈ Set.Ioi (1 : ℝ) from h), zero_add]
      have h1 := (hsub.trans w076390).trans_le hB1
      calc _ = _ := hsplit
        _ ≤ _ := add_le_add h1 hA1
        _ = _ := add_comm _ _
    · rw [MeasureTheory.integral_undef hint]
      exact add_nonneg (mul_nonneg (mul_nonneg hC₁ (Real.exp_pos _).le) hI₁)
        (mul_nonneg (mul_nonneg hA₂ (Real.exp_pos _).le) hI₂)
  have hy₁ : max (z.re - 1) 0 + 1 ≤ ‖z‖ + m := by
    have := max_le (show z.re - 1 ≤ ‖z‖ + P.k by
        linarith [le_abs_self z.re, Complex.abs_re_le_norm z, P.hk])
      (show (0 : ℝ) ≤ ‖z‖ + P.k by linarith [norm_nonneg z, P.hk])
    rw [w358442]; linarith
  have hy₂ : max (P.k - z.re - 1) 0 + 1 ≤ ‖z‖ + m := by
    have := max_le (show P.k - z.re - 1 ≤ ‖z‖ + P.k by
        linarith [neg_abs_le z.re, Complex.abs_re_le_norm z, P.hk])
      (show (0 : ℝ) ≤ ‖z‖ + P.k by linarith [norm_nonneg z, P.hk])
    rw [w358442]; linarith
  obtain ⟨X, w836095⟩ : ∃ X : ℝ, X = ‖z‖ ^ (3 / 2 : ℝ) := ⟨_, rfl⟩
  have w462571 := w673580 ‖z‖ m (norm_nonneg _) hm
  rw [← w836095] at w462571
  have hmp : 0 ≤ m ^ (3 / 2 : ℝ) := Real.rpow_nonneg hm _
  have he : ∀ (w770960 y : ℝ), 0 ≤ w770960 → w770960 ≤ D₁ + D₂ → 0 ≤ y → y ≤ ‖z‖ + m →
      Real.exp (w770960 * y ^ (3 / 2 : ℝ)) ≤
        Real.exp (4 * (D₁ + D₂) * m ^ (3 / 2 : ℝ)) * Real.exp (4 * (D₁ + D₂) * X) := by
    intro w770960 y w793388 w348618 hy0 hy
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : y ^ (3 / 2 : ℝ) ≤ (‖z‖ + m) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hy0 hy (by norm_num)
    have h2 : 0 ≤ y ^ (3 / 2 : ℝ) := Real.rpow_nonneg hy0 _
    nlinarith [mul_le_mul_of_nonneg_right w348618 h2,
      mul_le_mul_of_nonneg_left (h1.trans w462571) (add_nonneg w731726 w027689)]
  have e1 := he D₁ _ w731726 (by linarith) (by have := le_max_right (z.re - 1) 0; linarith) hy₁
  have e2 := he D₂ _ w027689 (by linarith)
    (by have := le_max_right (P.k - z.re - 1) 0; linarith) hy₂
  calc ‖P.Λ₀ z‖ ≤ _ := hnorm.trans w137697
    _ ≤ C₁ * (Real.exp (4 * (D₁ + D₂) * m ^ (3 / 2 : ℝ)) * Real.exp (4 * (D₁ + D₂) * X)) * I₁ +
        ‖P.ε‖ * C₂ * (Real.exp (4 * (D₁ + D₂) * m ^ (3 / 2 : ℝ)) *
          Real.exp (4 * (D₁ + D₂) * X)) * I₂ :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hC₁) hI₁)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hA₂) hI₂)
    _ = A * Real.exp (4 * (D₁ + D₂) * m ^ (3 / 2 : ℝ)) * Real.exp (4 * (D₁ + D₂) * X) := by
      rw [w948971]; ring
    _ ≤ _ := by
      rw [w836095]
      exact mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (norm_nonneg z) _)))
        (Real.exp_pos _).le
        (le_trans (by linarith : (0 : ℝ) ≤ 4 * (D₁ + D₂)) (le_max_right _ _))

end w838313

end v648205
