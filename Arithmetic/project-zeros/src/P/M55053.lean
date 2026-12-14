module
public import P.M48366
public import P.M08298
public import P.M60352
public import P.M01917
public import P.M38826
public import P.M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w185988

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080}

private theorem w638377 {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ μ, 0 ≤ f μ)
    (h1 : ∀ μ, f μ ≤ 1) {Y : ℝ} (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < Y) :
    IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' hg (hf.div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
  have hμ0 : (0 : ℝ) < μ := hμ
  by_cases h : f μ = 0
  · simp only [h, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
  · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs μ h), Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (h0 μ) hμ0.le), div_eq_mul_inv]
    calc f μ * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr; exact h1 μ
      _ = μ⁻¹ := one_mul _

private theorem w003114 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0)
    (hi1 : ∀ m, IntegrableOn (fun μ => ((a m μ - θ : ℝ≥0) : ℝ) * (a m μ - θ : ℝ≥0) / μ) (Set.Ioi 0))
    (w264240 : ∀ m, IntegrableOn (fun μ => ((a m μ - θ : ℝ≥0) : ℝ) / μ) (Set.Ioi 0)) :
    w081091 n a (fun m μ => a m μ - θ) =
      w081091 n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) + θ * w604244 n (fun m μ => a m μ - θ) := by
  unfold w081091 w604244
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul, ← integral_add (hi1 m) ((w264240 m).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  rcases le_total θ (a m μ) with h | h
  · simp only [NNReal.coe_sub h]
    ring
  · simp only [tsub_eq_zero_of_le h, NNReal.coe_zero]
    ring

private theorem w465786 {T N θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hN : N ≤ T ^ (1 / 2000 : ℝ))
    (w965683 : 0 ≤ θ) (hθ : θ ≤ 1) :
    T ^ (-((1 / 3 : ℝ) ^ 1)) + 10 * T ^ (-((1 / 3 : ℝ) ^ 1)) * N + θ * (1 / T) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le one_pos w857782
  set s := T ^ (-(1 / 3 : ℝ) + 1 / 2000) with hs
  have hs0 : 0 ≤ s := by positivity
  have he1 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ s := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have he0 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by positivity
  have heN : T ^ (-((1 / 3 : ℝ) ^ 1)) * N ≤ s := by
    have hN' : N ≤ T ^ (1 / 2000 : ℝ) := hN
    calc T ^ (-((1 / 3 : ℝ) ^ 1)) * N ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hN' he0
      _ = s := by rw [hs, ← Real.rpow_add w404670]; norm_num
  have hinv : 1 / T ≤ s := by
    rw [hs, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w437934 : θ * (1 / T) ≤ s := by
    have : 0 ≤ 1 / T := by positivity
    nlinarith
  have h12 : (12 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : (12 : ℝ) ^ (100 : ℝ) ≤ T := by
      rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine le_trans ?_ hT
      calc (12 : ℝ) ^ (100 : ℕ) ≤ (10 : ℝ) ^ (200 : ℕ) := by norm_num
        _ ≤ (10 : ℝ) ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc (12 : ℝ) = ((12 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num), show (100 : ℝ) * (1 / 100) = 1 by norm_num, Real.rpow_one]
      _ ≤ T ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hfin : T ^ (1 / 100 : ℝ) * s ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    rw [hs, ← Real.rpow_add w404670]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  nlinarith

theorem w403193 (hT : w841544 sc) {θ : ℝ≥0} (hθ : θ ≤ 1) {q Q Q₂ : ℕ} [NeZero q] [NeZero Q] [NeZero Q₂]
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (w435889 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) {a : ℕ → ℝ → ℝ≥0}
    (w008289 : w.w514595 sc Q a) (w113563 : w.w514595 sc Q fun m μ => a m μ - θ) (w874257 : w.w514595 sc Q₂ a)
    {ζ : w551197 w sc q a} {w791017 : w551197 w sc q fun m μ => a m μ - θ} (hζ : w464626 ζ) (w446229 : w464626 w791017)
    {X : w131897 → ZMod q} (hX : w369767 X) :
    w081091 sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) - v670591 sc 2 ≤
      w530770 ((w145985 θ ζ.tow889322).Y X) (w791017.Y X) := by
  classical
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w722820 : 1 ≤ sc.Y := by linarith [sc.w581903]
  set w219439 : ℝ := sc.T ^ (1 / 2000 : ℝ) with w790263
  have w285842 : 1 ≤ w219439 := Real.one_le_rpow w857782 (by norm_num)
  have w682156 : w219439 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w225140 : w219439 ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [w790263, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  have w156420 : ∀ {c : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc Q c), w081091 sc.n c c ≤ w219439 ^ 2 := by
    intro c J
    have hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
      ⟨(J.supp m μ h).1, lt_of_lt_of_le (J.supp m μ h).2 sc.w498222⟩
    rw [w225140]
    exact (w957713 J.w321324.1 J.le_one w722820 hs).trans hT.2.1
  have hga := w156420 w008289
  have hgr := w156420 w113563
  have hle : Le (w549808 Q q) w008289.tow223076.tow889322 ζ.tow889322 (v670591 sc 1) :=
    w719659 (fun m μ => le_refl (a m μ)) w008289 w008289 hQ₂ w435889 w874257 hζ hQ w869645 hT
  have hy : ∀ X : w131897 → ZMod q, w369767 X → w225675 (ζ.tow889322.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X' hX'
    have h1 := (abs_le.mp (hζ.w803044 X' hX')).2
    have hsq : (sc.T ^ (1 / 2 : ℝ)) ^ 2 = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
    have w222632 : w219439 ^ 2 ≤ sc.T - 1 := by
      rw [w225140]
      have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
        have h : (2 : ℝ) ^ (2 : ℝ) ≤ sc.T := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact le_trans (le_trans (by norm_num : ((2 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
        calc (2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
          _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
      nlinarith
    have hinv : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; exact w857782
    have hn2 : w225675 (ζ.tow889322.Y X') ^ 2 ≤ (sc.T ^ (1 / 2 : ℝ)) ^ 2 := by
      show w225675 (ζ.Y X') ^ 2 ≤ _
      rw [hsq]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hn2
  have hip := w625948 hT w285842 w682156 hga hgr (id : ZMod q → ZMod q)
    (by simpa using v477383.w546029 (Equiv.refl (ZMod q))) w008289 ζ.tow889322 hy hle hQ w869645 w113563 w446229 hX
  obtain ⟨E, -, w669738⟩ := w264918 Unit hX.1
  obtain ⟨B, hB, -⟩ := w369767.w503276 hX w669738.symm
  have hfix : v050344 X (ζ.Y X) := ζ.fix X hX
  have hfr : v050344 X (w791017.Y X) := w791017.fix X hX
  have w469651 : (w145985 θ ζ.tow889322).Y X = w831599 X (ζ.Y X ⊞₂ θ • B.v480196 w.A.tow058570) := w705388 hB hfix θ
  have w424751 := (w304560 (w140289 X).1 (w140289 X).2 (ζ.Y X ⊞₂ θ • B.v480196 w.A.tow058570)).2.2.1
    (w791017.Y X) hfr
  have w046396 := w828581 (w791017.Y X) (ζ.Y X) (θ • B.v480196 w.A.tow058570)
  have w387345 : w530770 (w791017.Y X) (θ • B.v480196 w.A.tow058570) = θ * w530770 (w791017.Y X) (B.v480196 w.A.tow058570) := by
    have h := w335579 1 θ (w791017.Y X) (B.v480196 w.A.tow058570)
    rw [one_smul, NNReal.coe_one, one_mul] at h
    exact h
  have w408410 : B.w662836 (w791017.Y X) := hfr.on hB.ge
  have w028350 := ((w036615.w224517 (W := w.A.tow058570) B).w584887 _).1 (w036615.w626181 w408410)
  rw [hB.top] at w028350
  have w193870 := (abs_le.mp (w446229.w489817 X hX)).2
  have hs : ∀ m μ, ((a m μ - θ : ℝ≥0) : ℝ) ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(w113563.supp m μ (by exact_mod_cast h)).1, lt_of_lt_of_le (w113563.supp m μ (by exact_mod_cast h)).2 sc.w498222⟩
  have hmeas : ∀ m, Measurable fun μ => ((a m μ - θ : ℝ≥0) : ℝ) := fun m =>
    measurable_coe_nnreal_real.comp (w113563.w321324.1 m)
  have w399561 : ∀ m μ, ((a m μ - θ : ℝ≥0) : ℝ) ≤ 1 := fun m μ => by exact_mod_cast w113563.le_one m μ
  have w759487 := w003114 sc.n a θ
    (fun m => w638377 ((hmeas m).mul (hmeas m)) (fun μ => by positivity)
      (fun μ => by nlinarith [w399561 m μ, NNReal.coe_nonneg (a m μ - θ)])
      (fun μ h => hs m μ (by rintro h'; exact h (by rw [h', zero_mul]))))
    (fun m => w638377 (hmeas m) (fun μ => by positivity) (w399561 m) (hs m))
  have w663229 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have w965683 : (0 : ℝ) ≤ θ := θ.2
  have w740289 := w465786 hT.1 (le_refl w219439) w965683 w663229
  have w262168 : (θ : ℝ) * w530770 (w791017.Y X) (w851296 w.A.tow058570 X) ≤
      θ * w604244 sc.n (fun m μ => a m μ - θ) + θ * (1 / sc.T) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) w965683
  have w826368 : (θ : ℝ) * w530770 (w791017.Y X) (B.v480196 w.A.tow058570) =
      -((θ : ℝ) * w530770 (w791017.Y X) (w851296 w.A.tow058570 X)) := by
    linear_combination (θ : ℝ) * w028350
  have w193755 : w530770 (ζ.Y X ⊞₂ θ • B.v480196 w.A.tow058570) (w791017.Y X) ≤
      w530770 (w831599 X (ζ.Y X ⊞₂ θ • B.v480196 w.A.tow058570)) (w791017.Y X) := w424751
  have w808304 : w081091 sc.n a (fun m μ => a m μ - θ) - v670591 sc 1 - 10 * v670591 sc 1 * w219439 ≤
      w530770 (ζ.Y X) (w791017.Y X) := hip
  rw [w469651]
  have hc1 : w530770 (w791017.Y X) (ζ.Y X) = w530770 (ζ.Y X) (w791017.Y X) := w044525 _ _
  have w009678 := w044525 (ζ.Y X ⊞₂ θ • B.v480196 w.A.tow058570) (w791017.Y X)
  unfold v670591 at w808304 ⊢
  linarith

end w920300.w648824.w185988
