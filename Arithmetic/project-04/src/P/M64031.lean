import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate
open w772194 (v506607 w142498 w292380)

theorem w662700 (φ α L A : ℝ) (hL : 0 < L) (hA : 0 < A) :
    Real.exp (-(φ + 2 * α)) * L = A * Real.exp (-(φ + α - (Real.log L - α - Real.log A))) := by
  have h : -(φ + α - (Real.log L - α - Real.log A)) =
      -(φ + 2 * α) + Real.log L - Real.log A := by
    ring
  rw [h, Real.exp_sub, Real.exp_add, Real.exp_log hL, Real.exp_log hA]
  field_simp

theorem w085689 {m : ℕ} (z : v506607 m) : 0 ≤ w142498 z :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem w123540 : w933913 := by
  intro w537204 w752587 w770113 w474631 w996902
  obtain ⟨c0, w577284⟩ := w474631
  refine ⟨Real.toNNReal (2 + 32 * max c0 0), ?_⟩
  intro n Y _ _ C a φ g ε M hC hpc hφ hε0 w316566 hg w749115
  haveI := hC.borel
  haveI := hC.second
  haveI := hC.t2
  have hG : C.w265654 := w537204.germ (n + 1) Y C hC
  have hM : C.w370008 := w537204.mass (n + 1) Y C hC
  have hF : C.w738162 := w537204.form (n + 1) Y C hC
  have w721173 := w752587 n a
  have w712869 : ∀ z, AnalyticAt ℂ (w282760 a) z := fun z => (w721173.1 z).1
  have hlc : Continuous (w282760 a) := continuous_iff_continuousAt.2 fun z => (w712869 z).continuousAt
  have w911698 : 0 ≤ max c0 0 := le_max_right _ _
  have hε2 : 0 < ε ^ 2 := by positivity
  have w671926 : 0 ≤ w142498 a := w085689 a
  set S : Set (v506607 (n + 1)) := C.base ∩ {z | ‖w282760 a z‖ < ε} with hS
  have hSo : IsOpen S := hC.isOpen.inter (isOpen_lt (continuous_norm.comp hlc) continuous_const)
  have w773264 : S ⊆ C.base := inter_subset_left
  have w898539 : MeasurableSet (C.p ⁻¹' S) := (hSo.preimage hC.cont).measurableSet
  have hCS : (C.v243971 S).w767388 := hG.restrict S hSo w773264
  have w707638 : (C.v243971 S).w265654 := w537204.germ (n + 1) Y _ hCS
  have w247499 : (C.v243971 S).w370008 := w537204.mass (n + 1) Y _ hCS
  obtain ⟨G, v, w305991, w050337, w405861⟩ := w577284 n Y C a g ε hC hε0 hg
  set κ : v506607 (n + 1) → ℝ := fun z => Real.log (1 + w142498 z) with hκ
  set f : v506607 (n + 1) → ℝ := fun z => Real.log (ε ^ 2 + ‖w282760 a z‖ ^ 2) with hf
  set K0 : ℝ := Real.log (2 * (1 + w142498 a)) with hK0
  set s : v506607 (n + 1) → ℝ := fun z => (f z - κ z) - K0 with hs
  have w958848 : ∀ z, ContDiffAt ℝ ∞ κ z ∧ ∀ w, 0 ≤ w292380 κ z w := fun z =>
    (w770113 (n + 1) z 1 one_pos).1 (Fin (n + 1)) (fun z => z) fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt z
  have hfd : ∀ z, ContDiffAt ℝ ∞ f z ∧
      ∀ w, w292380 f z w =
        ε ^ 2 * ‖fderiv ℂ (w282760 a) z w‖ ^ 2 / (ε ^ 2 + ‖w282760 a z‖ ^ 2) ^ 2 :=
    fun z => (w770113 (n + 1) z (ε ^ 2) hε2).2 (w282760 a) (w712869 z)
  have hfl : ∀ z w, 0 ≤ w292380 f z w := fun z w => by rw [(hfd z).2 w]; positivity
  have w361782 : ∀ z, ContDiffAt ℝ ∞ s z := fun z =>
    ((hfd z).1.sub (w958848 z).1).sub contDiffAt_const
  have w052155 : ∀ z w, w292380 s z w = w292380 f z w - w292380 κ z w := by
    intro z w
    have h2 : ∀ {q : v506607 (n + 1) → ℝ}, ContDiffAt ℝ ∞ q z → ContDiffAt ℝ 2 q z :=
      fun h => h.of_le (by exact WithTop.coe_le_coe.mpr le_top)
    have e1 := w537204.second.w074797 (n + 1) (fun z => f z - κ z) (fun _ => K0) K0 z w
      (h2 ((hfd z).1.sub (w958848 z).1)) contDiffAt_const
    have e2 := w537204.second.w074797 (n + 1) f κ 0 z w (h2 (hfd z).1) (h2 (w958848 z).1)
    calc w292380 s z w = w292380 (fun z => f z - κ z) z w - w292380 (fun _ => K0) z w := e1.2.1
      _ = w292380 f z w - w292380 κ z w := by rw [e1.2.2.2.1, sub_zero]; exact e2.2.1
  have hs0 : ∀ z, s z ≤ 0 := by
    intro z
    have hz := w085689 z
    have hl := (w721173.1 z).2.1
    have w475722 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le w316566
    have key : ε ^ 2 + ‖w282760 a z‖ ^ 2 ≤ (1 + w142498 z) * (2 * (1 + w142498 a)) := by
      nlinarith [mul_nonneg w671926 hz]
    have : f z ≤ κ z + K0 := by
      simp only [hf, hκ, hK0]
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) key
    simp only [hs]; linarith
  set φ' : Y → ℝ := fun x => φ x + κ (C.p x) with hφ'
  have w154184 : ContDiffOn ℝ ∞ κ C.base := fun z _ => (w958848 z).1.contDiffWithinAt
  have w378092 := hF.w499190 φ κ hφ.1 w154184
  have w905566 : C.w969028 φ' :=
    ⟨w378092.1, fun x hx w => by
      rw [w378092.2 x hx w]; exact add_nonneg (hφ.2 x hx w) ((w958848 _).2 w)⟩
  set F : Y → ℝ := (C.p ⁻¹' S).indicator (fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2)
    with w517647
  set h : Y → ℝ := fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * Real.exp (-φ' x) with hh
  have w826622 : (fun x => F x * Real.exp (-φ' x)) = (C.p ⁻¹' S).indicator h := by
    funext x
    exact (Set.indicator_mul_left (C.p ⁻¹' S) (fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2)
      (fun x => Real.exp (-φ' x))).symm
  have w783857 : ContinuousOn g (C.p ⁻¹' S) := (w707638.smooth ℂ g (w707638.w499379 g hg).1).1
  have hφc : ContinuousOn φ' C.v202846 := (hG.smooth ℝ φ' w905566.1).1
  have w163160 : C.p ⁻¹' S ⊆ C.v202846 := preimage_mono w773264
  have w270960 : ContinuousOn h (C.p ⁻¹' S) :=
    (continuousOn_const.mul (w783857.norm.pow 2)).mul (hφc.mono w163160).neg.rexp
  have w844297 : AEStronglyMeasurable h (C.μ.restrict (C.p ⁻¹' S)) := (w247499.cont ℝ h w270960).1
  have w767044 : ∀ x, 0 ≤ h x := fun x =>
    mul_nonneg (mul_nonneg (div_nonneg w911698 hε2.le) (sq_nonneg _)) (Real.exp_pos _).le
  have w745081 : ∫⁻ x in C.p ⁻¹' S, ENNReal.ofReal (h x) ∂C.μ ≤
      ENNReal.ofReal (max c0 0) * M := by
    have e : ∀ x, ENNReal.ofReal (h x) =
        ENNReal.ofReal (max c0 0 / ε ^ 2) * wt g (φ + C.α) x := by
      intro x
      rw [wt, ← ENNReal.ofReal_mul (div_nonneg w911698 hε2.le)]
      congr 1
      simp only [hh, mul_assoc]
      rfl
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (max c0 0 / ε ^ 2) * ∫⁻ x in C.p ⁻¹' S, wt g (φ + C.α) x ∂C.μ
        ≤ ENNReal.ofReal (max c0 0 / ε ^ 2) * (ENNReal.ofReal (ε ^ 2) * M) := by gcongr
      _ = ENNReal.ofReal (max c0 0) * M := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg w911698 hε2.le),
          div_mul_cancel₀ _ hε2.ne']
  have hhi : IntegrableOn h (C.p ⁻¹' S) C.μ := by
    refine ⟨w844297, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall w767044)]
    exact lt_of_le_of_lt w745081 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
  have hint : Integrable (fun x => F x * Real.exp (-φ' x)) C.μ := by
    rw [w826622, integrable_indicator_iff w898539]; exact hhi
  have w167635 : ∀ x ∈ C.v202846, 0 ≤ F x ∧ ∀ w, 0 ≤ C.w499190 φ' x w + w292380 s (C.p x) w ∧
      ‖v908891 (v x) w‖ ^ 2 ≤ F x * (C.w499190 φ' x w + w292380 s (C.p x) w) := by
    intro x hx
    have hsum : ∀ w, C.w499190 φ' x w + w292380 s (C.p x) w = C.w499190 φ x w + w292380 f (C.p x) w := by
      intro w; rw [w378092.2 x hx w, w052155]; ring
    have hF0 : 0 ≤ F x :=
      Set.indicator_nonneg (fun y _ => mul_nonneg (div_nonneg w911698 hε2.le) (sq_nonneg _)) x
    refine ⟨hF0, fun w => ?_⟩
    rw [hsum w]
    have hpos : 0 ≤ C.w499190 φ x w + w292380 f (C.p x) w := add_nonneg (hφ.2 x hx w) (hfl _ w)
    refine ⟨hpos, ?_⟩
    obtain ⟨-, -, w965006, hb⟩ := w405861 x hx
    by_cases hxS : x ∈ C.p ⁻¹' S
    · have w644548 : F x = max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 := Set.indicator_of_mem hxS _
      rw [w644548]
      calc ‖v908891 (v x) w‖ ^ 2 ≤ c0 / ε ^ 2 * ‖g x‖ ^ 2 * w292380 f (C.p x) w := hb w
        _ ≤ max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * w292380 f (C.p x) w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_left _ _) hε2.le) (sq_nonneg _)) (hfl _ w)
        _ ≤ max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * (C.w499190 φ x w + w292380 f (C.p x) w) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (div_nonneg w911698 hε2.le) (sq_nonneg _))
          linarith [hφ.2 x hx w]
    · have w964068 : ε ≤ ‖w282760 a (C.p x)‖ := by
        by_contra hlt
        exact hxS ⟨hx, lt_of_not_ge hlt⟩
      have hp0 : v908891 (0 : v506607 (n + 1)) w = 0 := by simp [v908891]
      rw [(w965006 w964068).2, hp0, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hF0 hpos
  obtain ⟨u, hu, w108786⟩ := w996902 (n + 1) Y C φ' F s v hC hpc w905566
    (fun z _ => (w361782 z).contDiffWithinAt) (fun z _ => hs0 z) w305991 hint w167635
  have w384548 : ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ' x) ∂C.μ) ≤
      8 * (ENNReal.ofReal (max c0 0) * M) := by
    rw [ENNReal.ofReal_mul (by norm_num), w826622, integral_indicator w898539,
      ofReal_integral_eq_lintegral_ofReal hhi (Eventually.of_forall w767044), ENNReal.ofReal_ofNat]
    gcongr
  refine ⟨fun x => G x - w282760 a (C.p x) * u x, w050337 u hu, fun x hx h0 => ?_, ?_⟩
  · obtain ⟨-, hon, -, -⟩ := w405861 x hx
    simp only [h0, zero_mul, sub_zero]
    exact hon h0
  have w890153 : Continuous s := continuous_iff_continuousAt.2 fun z => (w361782 z).continuousAt
  have huc : ContinuousOn u C.v202846 := (hG.smooth ℂ u hu.1).1
  set h2 : Y → ℝ := fun x => ‖u x‖ ^ 2 * Real.exp (-(φ' x - s (C.p x))) with w004599
  have w964632 : ContinuousOn h2 C.v202846 :=
    (huc.norm.pow 2).mul (hφc.sub (w890153.comp hC.cont).continuousOn).neg.rexp
  have w763591 : AEMeasurable (fun x => ENNReal.ofReal (h2 x)) C.μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hM.cont ℝ h2 w964632).1.aemeasurable
  have w848249 : 0 ≤ 4 * (1 + w142498 a) := by linarith
  have w760580 : ∀ᵐ x ∂C.μ, wt (fun x => G x - w282760 a (C.p x) * u x) (φ + 2 • C.α) x ≤
      2 * (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x +
        ENNReal.ofReal (4 * (1 + w142498 a)) * ENNReal.ofReal (h2 x) := by
    filter_upwards [hM.w709814] with x hx
    obtain ⟨w048693, -, w965006, -⟩ := w405861 x hx
    have hαx : 0 ≤ C.α x :=
      Real.log_nonneg (by linarith [w085689 (C.p x)])
    have w727385 : (φ + 2 • C.α) x = φ x + 2 * C.α x := by
      simp only [Pi.add_apply, Pi.smul_apply, two_nsmul]; ring
    set e := Real.exp (-(φ + 2 • C.α) x) with he
    have he0 : 0 < e := Real.exp_pos _
    have hL : 0 < ε ^ 2 + ‖w282760 a (C.p x)‖ ^ 2 := by positivity
    have w759487 : e * (ε ^ 2 + ‖w282760 a (C.p x)‖ ^ 2) =
        2 * (1 + w142498 a) * Real.exp (-(φ' x - s (C.p x))) := by
      rw [he, w727385]
      exact w662700 _ _ _ _ hL (by linarith)
    have hr : ‖G x - w282760 a (C.p x) * u x‖ ^ 2 * e ≤
        2 * (‖G x‖ ^ 2 * e) + 4 * (1 + w142498 a) * h2 x := by
      have e1 : ‖G x - w282760 a (C.p x) * u x‖ ≤ ‖G x‖ + ‖w282760 a (C.p x)‖ * ‖u x‖ :=
        (norm_sub_le _ _).trans (by rw [norm_mul])
      have e2 : ‖G x - w282760 a (C.p x) * u x‖ ^ 2 ≤
          2 * ‖G x‖ ^ 2 + 2 * (‖w282760 a (C.p x)‖ ^ 2 * ‖u x‖ ^ 2) := by
        nlinarith [norm_nonneg (G x - w282760 a (C.p x) * u x), norm_nonneg (G x),
          mul_nonneg (norm_nonneg (w282760 a (C.p x))) (norm_nonneg (u x)),
          sq_nonneg (‖G x‖ - ‖w282760 a (C.p x)‖ * ‖u x‖)]
      calc ‖G x - w282760 a (C.p x) * u x‖ ^ 2 * e
          ≤ (2 * ‖G x‖ ^ 2 + 2 * (‖w282760 a (C.p x)‖ ^ 2 * ‖u x‖ ^ 2)) * e :=
            mul_le_mul_of_nonneg_right e2 he0.le
        _ = 2 * (‖G x‖ ^ 2 * e) + 2 * ‖u x‖ ^ 2 * (e * ‖w282760 a (C.p x)‖ ^ 2) := by ring
        _ ≤ 2 * (‖G x‖ ^ 2 * e) +
              2 * ‖u x‖ ^ 2 * (e * (ε ^ 2 + ‖w282760 a (C.p x)‖ ^ 2)) := by
            gcongr; linarith
        _ = 2 * (‖G x‖ ^ 2 * e) + 4 * (1 + w142498 a) * h2 x := by rw [w759487, w004599]; ring
    have w415612 : ENNReal.ofReal (‖G x‖ ^ 2 * e) ≤ (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x := by
      by_cases hxS : x ∈ C.p ⁻¹' S
      · rw [Set.indicator_of_mem hxS, wt]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) w048693 2) _ he0.le (sq_nonneg _)
        rw [he, w727385, Real.exp_le_exp, Pi.add_apply]
        linarith
      · have w964068 : ε ≤ ‖w282760 a (C.p x)‖ := by
          by_contra hlt
          exact hxS ⟨hx, lt_of_not_ge hlt⟩
        rw [Set.indicator_of_notMem hxS, (w965006 w964068).1, norm_zero, zero_pow two_ne_zero,
          zero_mul, ENNReal.ofReal_zero]
    calc wt (fun x => G x - w282760 a (C.p x) * u x) (φ + 2 • C.α) x
        = ENNReal.ofReal (‖G x - w282760 a (C.p x) * u x‖ ^ 2 * e) := rfl
      _ ≤ ENNReal.ofReal (2 * (‖G x‖ ^ 2 * e) + 4 * (1 + w142498 a) * h2 x) :=
          ENNReal.ofReal_le_ofReal hr
      _ = 2 * ENNReal.ofReal (‖G x‖ ^ 2 * e) +
            ENNReal.ofReal (4 * (1 + w142498 a)) * ENNReal.ofReal (h2 x) := by
          rw [ENNReal.ofReal_add (by positivity) (mul_nonneg w848249 (by positivity)),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul w848249, ENNReal.ofReal_ofNat]
      _ ≤ _ := by gcongr
  have hE : ENNReal.ofReal (ε ^ 2) ≤ 1 := ENNReal.ofReal_le_one.2 (pow_le_one₀ hε0.le w316566)
  calc ∫⁻ x, wt (fun x => G x - w282760 a (C.p x) * u x) (φ + 2 • C.α) x ∂C.μ
      ≤ ∫⁻ x, 2 * (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x +
          ENNReal.ofReal (4 * (1 + w142498 a)) * ENNReal.ofReal (h2 x) ∂C.μ := lintegral_mono_ae w760580
    _ = 2 * ∫⁻ x in C.p ⁻¹' S, wt g (φ + C.α) x ∂C.μ +
          ENNReal.ofReal (4 * (1 + w142498 a)) *
            ∫⁻ x, wt u (fun x => φ' x - s (C.p x)) x ∂C.μ := by
        rw [lintegral_add_right' _ (w763591.const_mul _), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator w898539]
        rfl
    _ ≤ 2 * (1 * M) +
          ENNReal.ofReal (4 * (1 + w142498 a)) * (8 * (ENNReal.ofReal (max c0 0) * M)) := by
        gcongr
        · exact w749115.trans (by gcongr)
        · exact w108786.trans w384548
    _ = ENNReal.ofReal (2 + 4 * (1 + w142498 a) * (8 * max c0 0)) * M := by
        rw [one_mul, ← ENNReal.ofReal_ofNat 8, ← mul_assoc (ENNReal.ofReal 8),
          ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ← ENNReal.ofReal_mul w848249,
          ← ENNReal.ofReal_ofNat 2, ← add_mul,
          ← ENNReal.ofReal_add (by norm_num) (mul_nonneg w848249 (by positivity))]
    _ ≤ ENNReal.ofReal (2 + 32 * max c0 0) * ENNReal.ofReal (1 + w142498 a) * M := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        gcongr
        nlinarith
    _ = _ := rfl

end w439130.w705092.v651840
