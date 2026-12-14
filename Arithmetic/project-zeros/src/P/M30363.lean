module

public import P.M04716
public import P.M92634
public import P.M06376
public import P.M05478
public import P.M70364
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace w920300

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace w269102

theorem w470736 {n : ℕ} (ρ : Fin n → ℂ) (g : ℂ → ℂ) (z : ℂ)
    (hg : Differentiable ℂ g) (hz : (∏ i, (z - ρ i)) * g z ≠ 0) :
    logDeriv (fun w => (∏ i, (w - ρ i)) * g w) z = ∑ i, (z - ρ i)⁻¹ + logDeriv g z := by
  have hP : ∏ i, (z - ρ i) ≠ 0 := left_ne_zero_of_mul hz
  have w101753 : g z ≠ 0 := right_ne_zero_of_mul hz
  have hi : ∀ i, z - ρ i ≠ 0 := fun i => (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
  have w990265 : (fun w => ∏ i, (w - ρ i)) = ∏ i ∈ Finset.univ, fun w => w - ρ i := by
    funext w; rw [Finset.prod_apply]
  show logDeriv ((fun w => ∏ i, (w - ρ i)) * g) z = _
  rw [logDeriv_mul z hP w101753 (by fun_prop) (hg z), w990265,
    logDeriv_prod (fun i _ => hi i) (fun i _ => by fun_prop)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [logDeriv_apply]

theorem w782459 (a γ t : ℝ) (ha : 0 < a) :
    ∫ u in t..t + 1, a / (a ^ 2 + (u - γ) ^ 2) ≤ Real.pi := by
  have hpos : ∀ u : ℝ, 0 < a ^ 2 + (u - γ) ^ 2 := fun u => by positivity
  have hderiv : ∀ u, HasDerivAt (fun u => Real.arctan ((u - γ) / a))
      (a / (a ^ 2 + (u - γ) ^ 2)) u := by
    intro u
    have h1 : HasDerivAt (fun u => (u - γ) / a) (1 / a) u :=
      ((hasDerivAt_id' u).sub_const γ).div_const a
    convert h1.arctan using 1
    field_simp
  have hcont : Continuous fun u : ℝ => a / (a ^ 2 + (u - γ) ^ 2) :=
    continuous_const.div (by fun_prop) (fun u => (hpos u).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont.intervalIntegrable _ _)]
  linarith [Real.arctan_lt_pi_div_two ((t + 1 - γ) / a),
    Real.neg_pi_div_two_lt_arctan ((t - γ) / a)]

theorem w391324 (D : v478720 sh) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (k : D.idx) (c : ℂ), c.re = 2 →
    ∃ (n : ℕ) (ρ : Fin n → ℂ), (n : ℝ) ≤ L * Real.log (2 + |c.im|) ∧ (∀ i, (ρ i).re ≤ 1 / 2) ∧
      ∀ z, ‖z - c‖ ≤ 13 / 8 → D.fn k z ≠ 0 →
        ‖logDeriv (D.fn k) z - ∑ i, (z - ρ i)⁻¹‖ ≤ L * Real.log (2 + |c.im|) := by
  obtain ⟨K, hK⟩ := w166495.w537355
  set C := D.C with w517777
  set B := D.B with w332491
  set a := Real.log (C ^ 2 + 2) + |B| * Real.log 3 with w692773
  set w763331 := a / Real.log 2 + |B| with w525469
  set w948014 := 1 + Real.log 14 / Real.log (15 / 14) with w196053
  set L := (1 / Real.log (15 / 14) + |K| * w948014) * w763331 with w842274
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w491648 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have w691473 : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
  have w080279 : 0 < Real.log (15 / 14) := Real.log_pos (by norm_num)
  have ha0 : 0 ≤ a := add_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg C]))
    (mul_nonneg (abs_nonneg B) w491648)
  have w565345 : 0 ≤ w763331 := add_nonneg (div_nonneg ha0 w667311.le) (abs_nonneg B)
  have w645919 : 0 ≤ w948014 := add_nonneg zero_le_one (div_nonneg w691473 w080279.le)
  have w465517 : 0 ≤ L := mul_nonneg (add_nonneg (div_nonneg zero_le_one w080279.le)
    (mul_nonneg (abs_nonneg K) w645919)) w565345
  refine ⟨L, w465517, fun k c hc => ?_⟩
  set x := |c.im| with w099048
  have hx0 : 0 ≤ x := abs_nonneg _
  have hfc : D.fn k c ≠ 0 := D.w566979 k c (by rw [hc]; norm_num)
  have w215363 : c = 2 + (c.im : ℂ) * I := by apply Complex.ext <;> simp [hc]
  have w800715 : 1 / C ≤ ‖D.fn k c‖ := by
    have h := D.lower k c.im
    rwa [← w215363] at h
  have w163632 : 0 < C := by
    by_contra hC
    push_neg at hC
    have h := D.w127987 k c (by rw [hc]; norm_num)
    have h1 : C * (1 + ‖c‖) ^ B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC (by positivity)
    exact hfc (norm_le_zero_iff.mp (h.trans h1))
  set Y := (5 + x) ^ |B| with w850221
  have w722820 : 1 ≤ Y := Real.one_le_rpow (by linarith) (abs_nonneg B)
  set M := C ^ 2 * Y + 2 with w357003
  have hM2 : 2 ≤ M := by nlinarith [sq_nonneg C]
  have hM : ∀ z, ‖z - c‖ ≤ 15 / 8 → ‖D.fn k z‖ ≤ M * ‖D.fn k c‖ := by
    intro z hz
    have w795422 : 0 ≤ z.re := by
      have h1 := (Complex.abs_re_le_norm (z - c)).trans hz
      rw [sub_re, hc] at h1
      linarith [(abs_le.mp h1).1]
    have w621878 : ‖c‖ ≤ 2 + x := by
      have h := Complex.norm_le_abs_re_add_abs_im c
      rw [hc] at h
      norm_num at h
      linarith
    have w815141 : ‖z‖ ≤ 4 + x := by
      have h := norm_add_le (z - c) c
      rw [sub_add_cancel] at h
      linarith
    have hgr := D.w127987 k z w795422
    have w462571 : (1 + ‖z‖) ^ B ≤ Y := by
      calc (1 + ‖z‖) ^ B ≤ (1 + ‖z‖) ^ |B| :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (le_abs_self B)
        _ ≤ Y := Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg B)
    have w523108 : ‖D.fn k z‖ ≤ C * Y := hgr.trans (mul_le_mul_of_nonneg_left w462571 w163632.le)
    calc ‖D.fn k z‖ ≤ C * Y := w523108
      _ = C ^ 2 * Y * (1 / C) := by field_simp
      _ ≤ C ^ 2 * Y * ‖D.fn k c‖ := mul_le_mul_of_nonneg_left w800715 (by positivity)
      _ ≤ M * ‖D.fn k c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have w518418 : Real.log (5 + x) ≤ Real.log 3 + Real.log (2 + x) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have w203211 : Real.log 2 ≤ Real.log (2 + x) := Real.log_le_log (by norm_num) (by linarith)
  have w246520 : 0 ≤ Real.log (2 + x) := w667311.le.trans w203211
  have w260099 : Real.log M ≤ w763331 * Real.log (2 + x) := by
    have w625586 : M ≤ (C ^ 2 + 2) * Y := by nlinarith [sq_nonneg C]
    have w349498 := mul_le_mul_of_nonneg_left w518418 (abs_nonneg B)
    have w824370 : a ≤ a / Real.log 2 * Real.log (2 + x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ w667311]
      exact mul_le_mul_of_nonneg_left w203211 ha0
    calc Real.log M ≤ Real.log ((C ^ 2 + 2) * Y) := Real.log_le_log (by linarith) w625586
      _ = Real.log (C ^ 2 + 2) + |B| * Real.log (5 + x) := by
          rw [Real.log_mul (by positivity) (by positivity), w850221, Real.log_rpow (by linarith)]
      _ ≤ a + |B| * Real.log (2 + x) := by rw [w692773]; linarith
      _ ≤ w763331 * Real.log (2 + x) := by rw [w525469, add_mul]; linarith
  have w043610 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  obtain ⟨n, ρ, g, hρ, hg, hg0, hfg⟩ := w166495.w188078 (D.fn k) c (D.w112260 k) hfc
  have hn := w166495.w782951 (D.fn k) g c n ρ M hg hρ hfg hfc hM
  have hq := w166495.w774694 (D.fn k) g c n ρ M hg hρ hfg hfc hM
  set A := Real.log M + n * Real.log 14 with w948971
  have w671926 : 0 ≤ A := add_nonneg w043610 (mul_nonneg (Nat.cast_nonneg n) w691473)
  have w354342 : ∀ z, ‖z - c‖ ≤ 7 / 4 → ‖g z‖ ≤ Real.exp A * ‖g c‖ := by
    intro z hz
    calc ‖g z‖ ≤ M * 14 ^ n * ‖g c‖ := hq z hz
      _ = Real.exp A * ‖g c‖ := by
          rw [w948971, Real.exp_add, Real.exp_log (by linarith), Real.exp_nat_mul,
            Real.exp_log (by norm_num)]
  have hBC := hK g c A hg hg0 w671926 w354342
  have hn' : (n : ℝ) ≤ Real.log M / Real.log (15 / 14) := by
    rw [le_div_iff₀ w080279]; exact hn
  have w328808 : L * Real.log (2 + x) = w763331 * Real.log (2 + x) / Real.log (15 / 14) +
      |K| * (w948014 * (w763331 * Real.log (2 + x))) := by
    rw [w842274]; ring
  have w220781 : 0 ≤ |K| * (w948014 * (w763331 * Real.log (2 + x))) := by positivity
  have w623877 : 0 ≤ w763331 * Real.log (2 + x) / Real.log (15 / 14) := by positivity
  have hA : A ≤ w948014 * (w763331 * Real.log (2 + x)) := by
    have h1 : (n : ℝ) * Real.log 14 ≤ Real.log M / Real.log (15 / 14) * Real.log 14 :=
      mul_le_mul_of_nonneg_right hn' w691473
    calc A = Real.log M + n * Real.log 14 := rfl
      _ ≤ Real.log M + Real.log M / Real.log (15 / 14) * Real.log 14 := by linarith
      _ = w948014 * Real.log M := by rw [w196053]; ring
      _ ≤ w948014 * (w763331 * Real.log (2 + x)) := mul_le_mul_of_nonneg_left w260099 w645919
  refine ⟨n, ρ, ?_, ?_, ?_⟩
  · have h1 : Real.log M / Real.log (15 / 14) ≤ w763331 * Real.log (2 + x) / Real.log (15 / 14) := by
      gcongr
    linarith
  · intro i
    by_contra h
    push_neg at h
    exact D.w566979 k (ρ i) h (by
      rw [hfg]
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)) _)
  · intro z hz hfz
    have w990265 : D.fn k = fun w => (∏ i, (w - ρ i)) * g w := funext hfg
    have hz' : (∏ i, (z - ρ i)) * g z ≠ 0 := by rw [← hfg]; exact hfz
    rw [w990265, w470736 ρ g z hg hz', add_sub_cancel_left]
    calc ‖logDeriv g z‖ ≤ K * A := hBC z hz
      _ ≤ |K| * A := mul_le_mul_of_nonneg_right (le_abs_self K) w671926
      _ ≤ |K| * (w948014 * (w763331 * Real.log (2 + x))) := mul_le_mul_of_nonneg_left hA (abs_nonneg K)
      _ ≤ L * Real.log (2 + x) := by linarith

end w269102

theorem v478720.w157998 (D : v478720 sh) : ∃ C : ℝ,
    (∀ (k : D.idx) (δ t : ℝ), 0 < δ → δ ≤ 1 →
      ∫ s in t..t + 1, |D.v668546 k δ s| ≤ C * Real.log (2 + |t|)) ∧
    ∀ (k : D.idx) (δ : ℝ) (s : ℂ), 0 < δ → δ ≤ 1 → 1 / 2 + δ ≤ s.re → s.re ≤ 3 →
      ‖logDeriv (D.fn k) s‖ ≤ C * Real.log (2 + |s.im|) / δ := by
  obtain ⟨L, w262360, hL⟩ := w269102.w391324 D
  have hpi := Real.pi_pos
  refine ⟨2 * (Real.pi + 1) * L, ?_, ?_⟩
  · intro k δ t hδ hδ1
    set c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * I with w839225
    have w180670 : c.re = 2 := by simp [c]
    have w230230 : c.im = t + 1 / 2 := by simp [c]
    obtain ⟨n, ρ, hn, hρ, hE⟩ := hL k c w180670
    rw [w230230] at hn hE
    set w553964 := Real.log (2 + |t + 1 / 2|) with w816386
    have w337848 : 0 ≤ w553964 := Real.log_nonneg (by linarith [abs_nonneg (t + 1 / 2)])
    have w079205 : w553964 ≤ 2 * Real.log (2 + |t|) := by
      have ht := abs_add_le t (1 / 2)
      have w846707 := abs_nonneg t
      rw [w816386, ← Real.log_rpow (by linarith)]
      apply Real.log_le_log (by linarith [abs_nonneg (t + 1 / 2)])
      rw [show (2 + |t|) ^ (2 : ℝ) = (2 + |t|) ^ (2 : ℕ) by norm_cast]
      norm_num at ht ⊢
      nlinarith
    set P : Fin n → ℝ → ℝ := fun i u =>
      (1 / 2 + δ - (ρ i).re) / ((1 / 2 + δ - (ρ i).re) ^ 2 + (u - (ρ i).im) ^ 2) with w799076
    have hai : ∀ i, 0 < 1 / 2 + δ - (ρ i).re := fun i => by linarith [hρ i]
    have w059498 : ∀ i u, 0 ≤ P i u := fun i u => div_nonneg (hai i).le (by positivity)
    have hcont : ∀ i, Continuous (P i) := fun i => by
      have hpos : ∀ u : ℝ, 0 < (1 / 2 + δ - (ρ i).re) ^ 2 + (u - (ρ i).im) ^ 2 :=
        fun u => by have := hai i; positivity
      exact continuous_const.div (by fun_prop) (fun u => (hpos u).ne')
    have w167635 : ∀ u ∈ Set.Icc t (t + 1), |D.v668546 k δ u| ≤ ∑ i, P i u + L * w553964 := by
      intro u hu
      set s : ℂ := 1 / 2 + δ + u * I with w039754
      have hr : (s - c).re = δ - 3 / 2 := by simp [s, c]; ring
      have hi : (s - c).im = u - t - 1 / 2 := by simp [s, c]; ring
      have w890153 : ‖s - c‖ ≤ 13 / 8 := by
        have hsq : ‖s - c‖ ^ 2 ≤ (13 / 8) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hr, hi]
          nlinarith [hu.1, hu.2]
        nlinarith [norm_nonneg (s - c)]
      have w596599 : D.fn k s ≠ 0 := D.w566979 k s (by simp [s]; linarith)
      have w745764 := hE s w890153 w596599
      have w795422 : ∀ i, ((s - ρ i)⁻¹).re = P i u := by
        intro i
        have h1 : (s - ρ i).re = 1 / 2 + δ - (ρ i).re := by simp [s]
        have h2 : (s - ρ i).im = u - (ρ i).im := by simp [s]
        rw [Complex.inv_re, Complex.normSq_apply, h1, h2, w799076]
        ring
      have hw : D.v668546 k δ u = (∑ i, (s - ρ i)⁻¹).re +
          (logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re := by
        rw [v478720.v668546, ← Complex.add_re, add_sub_cancel]
      rw [hw, Complex.re_sum]
      simp only [w795422]
      calc |∑ i, P i u + (logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re|
          ≤ |∑ i, P i u| + |(logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re| := abs_add_le _ _
        _ ≤ ∑ i, P i u + L * w553964 := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => w059498 i u)]
          exact add_le_add le_rfl ((Complex.abs_re_le_norm _).trans w745764)
    have w491519 : IntervalIntegrable (fun u => ∑ i, P i u) volume t (t + 1) :=
      (continuous_finset_sum _ fun i _ => hcont i).intervalIntegrable _ _
    have w481115 : ∀ i, ∫ u in t..t + 1, P i u ≤ Real.pi := fun i =>
      w269102.w782459 _ _ t (hai i)
    calc ∫ s in t..t + 1, |D.v668546 k δ s| ≤ ‖∫ s in t..t + 1, |D.v668546 k δ s|‖ :=
          Real.le_norm_self _
      _ ≤ ∫ u in t..t + 1, (∑ i, P i u + L * w553964) := by
          apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          · exact Filter.Eventually.of_forall fun u hu => by
              rw [Real.norm_eq_abs, abs_abs]; exact w167635 u ⟨hu.1.le, hu.2⟩
          · exact w491519.add intervalIntegrable_const
      _ = (∑ i, ∫ u in t..t + 1, P i u) + L * w553964 := by
          rw [intervalIntegral.integral_add w491519 intervalIntegrable_const,
            intervalIntegral.integral_finset_sum fun i _ => (hcont i).intervalIntegrable _ _,
            intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
      _ ≤ (∑ _i : Fin n, Real.pi) + L * w553964 := by
          gcongr with i
          exact w481115 i
      _ = n * Real.pi + L * w553964 := by simp
      _ ≤ (Real.pi + 1) * (L * w553964) := by nlinarith
      _ ≤ (Real.pi + 1) * (L * (2 * Real.log (2 + |t|))) := by gcongr
      _ = 2 * (Real.pi + 1) * L * Real.log (2 + |t|) := by ring
  · intro k δ s hδ hδ1 hs1 w344415
    set c : ℂ := 2 + (s.im : ℂ) * I with w839225
    have w180670 : c.re = 2 := by simp [c]
    have w230230 : c.im = s.im := by simp [c]
    obtain ⟨n, ρ, hn, hρ, hE⟩ := hL k c w180670
    rw [w230230] at hn hE
    have w890153 : ‖s - c‖ ≤ 13 / 8 := by
      have h := Complex.norm_le_abs_re_add_abs_im (s - c)
      have hr : (s - c).re = s.re - 2 := by simp [c]
      have hi : (s - c).im = 0 := by simp [c]
      rw [hr, hi, abs_zero, add_zero] at h
      have : |s.re - 2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have w596599 : D.fn k s ≠ 0 := D.w566979 k s (by linarith)
    have w745764 := hE s w890153 w596599
    have hsum : ‖∑ i, (s - ρ i)⁻¹‖ ≤ n / δ := by
      calc ‖∑ i, (s - ρ i)⁻¹‖ ≤ ∑ i, ‖(s - ρ i)⁻¹‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, 1 / δ := Finset.sum_le_sum fun i _ => by
            rw [norm_inv, one_div]
            apply inv_anti₀ hδ
            calc δ ≤ (s - ρ i).re := by rw [sub_re]; linarith [hρ i]
              _ ≤ ‖s - ρ i‖ := Complex.re_le_norm _
        _ = n / δ := by simp [div_eq_mul_inv]
    set w553964 := Real.log (2 + |s.im|) with w816386
    have hlg : 0 ≤ w553964 := Real.log_nonneg (by linarith [abs_nonneg s.im])
    have w619199 : 0 ≤ L * w553964 := mul_nonneg w262360 hlg
    calc ‖logDeriv (D.fn k) s‖
        = ‖(logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹) + ∑ i, (s - ρ i)⁻¹‖ := by
          rw [sub_add_cancel]
      _ ≤ L * w553964 + n / δ := (norm_add_le _ _).trans (add_le_add w745764 hsum)
      _ ≤ L * w553964 / δ + L * w553964 / δ := by
          gcongr
          exact le_div_self w619199 hδ hδ1
      _ = 2 * (L * w553964) / δ := by ring
      _ ≤ 2 * (Real.pi + 1) * L * w553964 / δ := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hpi.le w619199])
            (inv_nonneg.mpr hδ.le)

end w920300
