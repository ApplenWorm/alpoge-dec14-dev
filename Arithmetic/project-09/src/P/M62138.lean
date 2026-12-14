import P.M61363
import P.M72681
import P.M85013
import P.M76303

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace w439130.w772194.w922196

open w421913

variable {n : ℕ}

theorem w140167 (hW : w095509) {Ω : Set (v506607 n)} (w976298 : IsOpen Ω)
    {φ₀ φ ψ : v506607 n → ℝ} (w835066 : ContDiffOn ℝ ∞ φ₀ Ω) (hφ₀ : ∀ y ∈ Ω, ∀ v, 0 ≤ w292380 φ₀ y v)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (w052155 : ∀ y ∈ Ω, ∀ v, w292380 φ₀ y v + 2 * w142498 (fun j => v809484 (fun z => (ψ z : ℂ)) y (w984732 j)) * w142498 v ≤
      w292380 φ y v)
    (η : ℕ → v506607 n → ℝ) (b : ℝ) (hη : ∀ k, w553128 Ω fun z => (η k z : ℂ))
    (w402930 : ∀ k z, η k z ∈ Icc (0 : ℝ) 1)
    (w237852 : ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧
      ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1)
    (α : v506607 n → v506607 n) (t : v506607 n → ℂ)
    (hα : AEStronglyMeasurable α (volume.restrict Ω)) (ht : AEStronglyMeasurable t (volume.restrict Ω))
    (w150875 : v296260 Ω (fun y => w142498 (α y)) (φ - ψ) < ⊤) (w262778 : v296260 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) < ⊤)
    (hT : ∀ θ, w553128 Ω θ → ∫ y in Ω, (∑ j, α y j * v809484 θ y (w984732 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y in Ω, t y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ))
    (hS : ∀ θ, w553128 Ω θ → ∀ j k, ∫ y in Ω, (α y k * w117638 θ y (w984732 j) - α y j * w117638 θ y (w984732 k)) = 0) :
    ∫⁻ y in Ω, ENNReal.ofReal (w292380 φ₀ y (α y) * Real.exp (-φ y)) ≤
      2 * v296260 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ)  := by
  classical
  have w605668 : MeasurableSet Ω := w976298.measurableSet
  have w887682 : ∀ k, ContDiff ℝ ∞ (η k) := fun k => by
    have h2 : (η k) = fun z => ((η k z : ℂ)).re := by ext; simp
    rw [h2]; exact reCLM.contDiff.comp (hη k).1
  have w046833 : ∀ k y, DifferentiableAt ℝ (η k) y := fun k y => (w887682 k).differentiable (by simp) y
  set w958949 : ℕ → v506607 n → Fin n → ℂ := fun k y j => v809484 (fun z => (η k z : ℂ)) y (w984732 j) with w916435
  set w190959 : ℕ → v506607 n → Fin n → ℂ := fun k y j => w117638 (fun z => (η k z : ℂ)) y (w984732 j) with w868870
  set w139060 : ℕ → v506607 n → v506607 n := fun k y => (η k y : ℂ) • α y with w031867
  set w420966 : ℕ → v506607 n → ℂ := fun k y => η k y * t y - Real.exp (-ψ y) * ∑ j, α y j * w958949 k y j with w256465
  set w910879 : ℕ → Fin n → Fin n → v506607 n → ℂ := fun k j l y => α y l * w190959 k y j - α y j * w190959 k y l
    with w369475
  have hFc : ∀ k, Continuous (fun y => fderiv ℝ (fun z => (η k z : ℂ)) y) := fun k =>
    (hη k).1.continuous_fderiv (by simp)
  have w290937 : ∀ k j, Continuous fun y => w958949 k y j := fun k j => by
    have := hFc k; simp only [w916435, v809484]; fun_prop
  have w104231 : ∀ k j, Continuous fun y => w190959 k y j := fun k j => by
    have := hFc k; simp only [w868870, w117638]; fun_prop
  have w680730 : AEStronglyMeasurable ψ (volume.restrict Ω) := hψ.continuousOn.aestronglyMeasurable w605668
  have w584886 : AEStronglyMeasurable φ (volume.restrict Ω) := hφ.continuousOn.aestronglyMeasurable w605668
  have w098946 : ∀ j, AEStronglyMeasurable (fun y => α y j) (volume.restrict Ω) := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable hα
  have ev : ∀ y ∈ Ω, ∀ᶠ k in atTop, η k y = 1 ∧ fderiv ℝ (fun z => (η k z : ℂ)) y = 0 := by
    intro y hy
    obtain ⟨k₀, hk₀⟩ := (w237852 y hy).2
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hloc : (fun z => (η k z : ℂ)) =ᶠ[𝓝 y] fun _ => (1 : ℂ) := hk₀.mono fun z hz => by simp [hz k hk]
    exact ⟨hk₀.self_of_nhds k hk, by rw [hloc.fderiv_eq]; simp⟩
  set B := max b 0 with w332491
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ y ∈ Ω, ∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ B * Real.exp (ψ y) := fun y hy k =>
    ((w237852 y hy).1 k).trans (by gcongr; exact le_max_left _ _)
  have w822037 : ∀ y ∈ Ω, ∀ k j, ‖w958949 k y j‖ ^ 2 ≤ B * Real.exp (ψ y) := by
    intro y hy k j
    have h1 := w638556 (w046833 k y) (w984732 j)
    have ha := w736608 j
    calc ‖w958949 k y j‖ ^ 2 ≤ (‖fderiv ℝ (η k) y‖ * 1) ^ 2 := by
          gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := by simpa using hB y hy k
  have w959699 : ∀ y ∈ Ω, ∀ k j, ‖w190959 k y j‖ ^ 2 ≤ B * Real.exp (ψ y) := by
    intro y hy k j
    have h1 := w584225 (w046833 k y) (w984732 j)
    have ha := w736608 j
    calc ‖w190959 k y j‖ ^ 2 ≤ (‖fderiv ℝ (η k) y‖ * 1) ^ 2 := by
          gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := by simpa using hB y hy k
  have w264644 : ∫⁻ y in Ω, ENNReal.ofReal (w142498 (α y) * Real.exp (-(φ y - ψ y))) ≠ ⊤ := by
    simpa [v296260] using w150875.ne
  have w205684 : v296260 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) =
      ∫⁻ y in Ω, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) := by
    simp only [v296260, Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  have w433601 : ∫⁻ y in Ω, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≠ ⊤ := by
    rw [← w205684]; exact w262778.ne
  have w155683 : AEMeasurable (fun y => ENNReal.ofReal (w142498 (α y) * Real.exp (-(φ y - ψ y))))
      (volume.restrict Ω) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
    refine AEStronglyMeasurable.mul ?_ (Real.continuous_exp.comp_aestronglyMeasurable (w584886.sub w680730).neg)
    unfold w142498
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (w098946 j).norm.pow 2
  have w603626 : ∀ y, Real.exp (-ψ y) ^ 2 * Real.exp (ψ y) * Real.exp (-(φ y - 2 * ψ y)) =
      Real.exp (-(φ y - ψ y)) := fun y => by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have w347995 : ∀ y, Real.exp (ψ y) * Real.exp (-φ y) = Real.exp (-(φ y - ψ y)) := fun y => by
    rw [← Real.exp_add]; ring_nf
  have w098450 : ∀ k, ∀ y ∈ Ω, ‖w420966 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤
      2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) + 2 * (n * B) * (w142498 (α y) * Real.exp (-(φ y - ψ y))) := by
    intro k y hy
    have w387727 := w402930 k y
    have hs : ‖∑ j, α y j * w958949 k y j‖ ^ 2 ≤ w142498 (α y) * (n * (B * Real.exp (ψ y))) := by
      refine (w218401 _ _).trans ?_
      gcongr
      · unfold w142498; positivity
      · unfold w142498
        calc ∑ j, ‖w958949 k y j‖ ^ 2 ≤ ∑ _j : Fin n, B * Real.exp (ψ y) :=
              Finset.sum_le_sum fun j _ => w822037 y hy k j
          _ = _ := by simp
    have w038255 : ‖(η k y : ℂ) * t y‖ ^ 2 ≤ ‖t y‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg w387727.1]
      have : η k y * ‖t y‖ ≤ ‖t y‖ := mul_le_of_le_one_left (norm_nonneg _) w387727.2
      exact pow_le_pow_left₀ (mul_nonneg w387727.1 (norm_nonneg _)) this 2
    have h2 : ‖(Real.exp (-ψ y) : ℂ) * ∑ j, α y j * w958949 k y j‖ ^ 2 =
        Real.exp (-ψ y) ^ 2 * ‖∑ j, α y j * w958949 k y j‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; ring
    have w688553 : ‖w420966 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤
        2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) + 2 * (n * B) * (w142498 (α y) * Real.exp (-(φ y - ψ y))) := by
      have hsub := w563295 ((η k y : ℂ) * t y) ((Real.exp (-ψ y) : ℂ) * ∑ j, α y j * w958949 k y j)
      rw [h2] at hsub
      have he := Real.exp_pos (-(φ y - 2 * ψ y))
      have w441559 := Real.exp_pos (-ψ y)
      rw [← w603626 y]
      have w654061 : 0 ≤ w142498 (α y) := by unfold w142498; positivity
      have key : ‖w420966 k y‖ ^ 2 ≤ 2 * ‖t y‖ ^ 2 +
          2 * (Real.exp (-ψ y) ^ 2 * (w142498 (α y) * (n * (B * Real.exp (ψ y))))) := by
        refine hsub.trans ?_
        gcongr
      calc ‖w420966 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤ (2 * ‖t y‖ ^ 2 +
          2 * (Real.exp (-ψ y) ^ 2 * (w142498 (α y) * (n * (B * Real.exp (ψ y)))))) *
            Real.exp (-(φ y - 2 * ψ y)) := by gcongr
        _ = _ := by ring
    exact w688553
  have w557107 : ∀ k j l, ∀ y ∈ Ω, ‖w910879 k j l y‖ ^ 2 * Real.exp (-φ y) ≤ 4 * B * (w142498 (α y) * Real.exp (-(φ y - ψ y))) := by
    intro k j l y hy
    have hsub := w563295 (α y l * w190959 k y j) (α y j * w190959 k y l)
    simp only [norm_mul, mul_pow] at hsub
    have h1 := w970712 (α y) l
    have h2 := w970712 (α y) j
    have h3 := w959699 y hy k j
    have h4 := w959699 y hy k l
    have w688553 : ‖w910879 k j l y‖ ^ 2 * Real.exp (-φ y) ≤ 4 * B * (w142498 (α y) * Real.exp (-(φ y - ψ y))) := by
      rw [← w347995 y]
      have he := Real.exp_pos (-φ y)
      have key : ‖w910879 k j l y‖ ^ 2 ≤ 4 * B * (w142498 (α y) * Real.exp (ψ y)) := by
        refine hsub.trans ?_
        have w654061 : 0 ≤ w142498 (α y) := by unfold w142498; positivity
        have hBe : 0 ≤ B * Real.exp (ψ y) := by positivity
        nlinarith [mul_le_mul h1 h3 (by positivity) w654061, mul_le_mul h2 h4 (by positivity) w654061]
      calc _ ≤ 4 * B * (w142498 (α y) * Real.exp (ψ y)) * Real.exp (-φ y) := by gcongr
        _ = _ := by ring
    exact w688553
  have w376781 : ∀ k, AEStronglyMeasurable (w420966 k) (volume.restrict Ω) := by
    intro k
    have h1 : AEStronglyMeasurable (fun y => (η k y : ℂ) * t y) (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp (w887682 k).continuous).aestronglyMeasurable.mul ht
    have h2 : AEStronglyMeasurable (fun y => (Real.exp (-ψ y) : ℂ) * ∑ j, α y j * w958949 k y j)
        (volume.restrict Ω) := by
      refine (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_exp.comp_aestronglyMeasurable w680730.neg)).mul ?_
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (w098946 j).mul (w290937 k j).aestronglyMeasurable
    exact h1.sub h2
  have hbt : ∀ k, ∀ y ∈ Ω, ENNReal.ofReal (‖w420966 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≤ (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (w142498 (α y) * Real.exp (-(φ y - ψ y)))) y := by
    intro k y hy
    have w688553 := w098450 k y hy
    calc ENNReal.ofReal (‖w420966 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≤ ENNReal.ofReal
          (2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
            2 * (n * B) * (w142498 (α y) * Real.exp (-(φ y - ψ y)))) := ENNReal.ofReal_le_ofReal w688553
      _ = _ := by
        have w654061 : 0 ≤ w142498 (α y) := by unfold w142498; positivity
        have hnB : 0 ≤ (n : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
        have hX : 0 ≤ ‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) := by positivity
        have hY : 0 ≤ w142498 (α y) * Real.exp (-(φ y - ψ y)) := by positivity
        rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg zero_le_two hnB) hY),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (mul_nonneg zero_le_two hnB),
          ENNReal.ofReal_mul zero_le_two]
        simp
  have w112793 : ∫⁻ y in Ω, (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (w142498 (α y) * Real.exp (-(φ y - ψ y)))) y ≠ ⊤ := by
    beta_reduce
    have hm1 : AEMeasurable (fun y => ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))))
        (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable
        ((ht.norm.pow 2).mul (Real.continuous_exp.comp_aestronglyMeasurable
          (w584886.sub (w680730.const_mul 2)).neg)))
    rw [lintegral_add_left' (hm1.const_mul _),
      lintegral_const_mul' _ _ (by simp),
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) w433601,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) w264644⟩
  have hbg : ∀ k j l, ∀ y ∈ Ω, ENNReal.ofReal (‖w910879 k j l y‖ ^ 2 * Real.exp (-φ y)) ≤ (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (w142498 (α y) * Real.exp (-(φ y - ψ y)))) y := by
    intro k j l y hy
    have w688553 := w557107 k j l y hy
    calc ENNReal.ofReal (‖w910879 k j l y‖ ^ 2 * Real.exp (-φ y)) ≤
          ENNReal.ofReal (4 * B * (w142498 (α y) * Real.exp (-(φ y - ψ y)))) := ENNReal.ofReal_le_ofReal w688553
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
        simp
  have w048693 : ∫⁻ y in Ω, (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (w142498 (α y) * Real.exp (-(φ y - ψ y)))) y ≠ ⊤ := by
    beta_reduce
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) w264644
  have w967706 : ∀ k, AEStronglyMeasurable (w139060 k) (volume.restrict Ω) := fun k =>
    ((Complex.continuous_ofReal.comp (w887682 k).continuous).aestronglyMeasurable).smul hα
  have w277888 : ∀ k j l, AEStronglyMeasurable (w910879 k j l) (volume.restrict Ω) := fun k j l =>
    ((w098946 l).mul (w104231 k j).aestronglyMeasurable).sub ((w098946 j).mul (w104231 k l).aestronglyMeasurable)
  have w307406 : ∀ k y, y ∉ tsupport (fun z => (η k z : ℂ)) →
      w139060 k y = 0 ∧ w420966 k y = 0 ∧ ∀ j l, w910879 k j l y = 0 := by
    intro k y hy
    have h2 := w144641 hy
    have h1 : η k y = 0 := by simpa using image_eq_zero_of_notMem_tsupport hy
    exact ⟨by simp [w031867, h1], by simp [w256465, w916435, v809484, h1, h2], fun j l => by simp [w369475, w868870, w117638, h2]⟩
  have w127178 : ∀ {E : Type} [NormedAddCommGroup E] (f : v506607 n → E),
      AEStronglyMeasurable f (volume.restrict Ω) → (∀ y ∉ Ω, f y = 0) → AEStronglyMeasurable f volume := by
    intro E _ f hf h0
    have : Ω.indicator f = f := indicator_eq_self.2 fun y hy => by
      by_contra h; exact hy (h0 y h)
    rw [← this]; exact (aestronglyMeasurable_indicator_iff w605668).2 hf
  have hfin : ∀ (k : ℕ) (f w : v506607 n → ℝ) (G : v506607 n → ENNReal), ContinuousOn w Ω →
      (∀ y ∉ tsupport (fun z => (η k z : ℂ)), f y = 0) → (∀ y, 0 ≤ f y) →
      (∀ y ∈ Ω, ENNReal.ofReal (f y * Real.exp (-w y)) ≤ G y) → ∫⁻ y in Ω, G y ≠ ⊤ →
      ∫⁻ y, ENNReal.ofReal (f y) < ⊤ := by
    intro k f w G hw w029106 w001537 hfG hG
    have hC : IsCompact (tsupport (fun z => (η k z : ℂ))) := (hη k).2.1
    have w166039 := (hη k).2.2
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn ((Real.continuous_exp.comp_continuousOn hw).mono w166039)
    have hsub : (fun y => ENNReal.ofReal (f y)).support ⊆ Ω := fun y hy => by
      by_contra h
      exact hy (by simp [w029106 y fun h' => h (w166039 h')])
    rw [← setLIntegral_eq_of_support_subset hsub]
    calc ∫⁻ y in Ω, ENNReal.ofReal (f y) ≤ ∫⁻ y in Ω, G y * ENNReal.ofReal (max M 0) := by
          refine setLIntegral_mono' w605668 fun y hy => ?_
          by_cases w567796 : y ∈ tsupport (fun z => (η k z : ℂ))
          · have h1 : Real.exp (w y) ≤ max M 0 := by
              have := hM y w567796
              simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
              exact this.trans (le_max_left _ _)
            have h2 : f y = f y * Real.exp (-w y) * Real.exp (w y) := by
              rw [mul_assoc, ← Real.exp_add]; simp
            have h3 : f y ≤ f y * Real.exp (-w y) * max M 0 := by
              calc f y = f y * Real.exp (-w y) * Real.exp (w y) := h2
                _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (w001537 y) (Real.exp_pos _).le)
            calc ENNReal.ofReal (f y) ≤ ENNReal.ofReal (f y * Real.exp (-w y) * max M 0) :=
                  ENNReal.ofReal_le_ofReal h3
              _ = ENNReal.ofReal (f y * Real.exp (-w y)) * ENNReal.ofReal (max M 0) :=
                  ENNReal.ofReal_mul' (le_max_right _ _)
              _ ≤ _ := mul_le_mul_left (hfG y hy) _
          · simp [w029106 y w567796]
      _ = (∫⁻ y in Ω, G y) * ENNReal.ofReal (max M 0) := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top hG.lt_top ENNReal.ofReal_lt_top
  have w466088 : ∀ j, ∫⁻ y in Ω, ENNReal.ofReal (‖α y j‖ ^ 2 * Real.exp (-(φ y - ψ y))) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top w264644 (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (w970712 _ _) (Real.exp_pos _).le))
  have w275355 : ContinuousOn (fun y => (Real.exp (-(φ y - ψ y)) : ℂ)) Ω :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.sub hψ.continuousOn).neg)
  have w456334 : ContinuousOn (fun y => (Real.exp (-(φ y - 2 * ψ y)) : ℂ)) Ω :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)).neg)
  have w000168 : ∀ k y, w142498 (w139060 k y) ≤ w142498 (α y) := by
    intro k y
    unfold w142498
    refine Finset.sum_le_sum fun i _ => ?_
    have := w402930 k y
    simp only [w031867, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [this.1, this.2])
  have step : ∀ k, ∫⁻ y in Ω, ENNReal.ofReal (w292380 φ₀ y (w139060 k y) * Real.exp (-φ y)) ≤
      2 * (∫⁻ y in Ω, ENNReal.ofReal (‖w420966 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖w910879 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2 := by
    intro k
    set w779472 := tsupport (fun z => (η k z : ℂ)) with hCs
    have hC : IsCompact w779472 := (hη k).2.1
    have w166039 : w779472 ⊆ Ω := (hη k).2.2
    obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ z in 𝓝ˢ w779472, η K z = 1 := by
      obtain ⟨K, hK⟩ := hC.elim_directed_cover (fun K => interior {z | ∀ k' ≥ K, η k' z = 1})
        (fun _ => isOpen_interior) (fun y hy => by
          obtain ⟨k₀, hk₀⟩ := (w237852 y (w166039 hy)).2
          exact mem_iUnion.2 ⟨k₀, mem_interior_iff_mem_nhds.2 hk₀⟩)
        (Monotone.directed_le fun K K' hKK' => interior_mono fun z hz k' hk' => hz k' (hKK'.trans hk'))
      exact ⟨K, Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hK)
        fun z hz => interior_subset hz K le_rfl⟩
    have hoff : ∀ y ∉ Ω, y ∉ w779472 := fun y hy h => hy (w166039 h)
    have w630199 : ∀ θ, w553128 Ω θ → ∫ y, (∑ j, w139060 k y j * v809484 θ y (w984732 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ∫ y, w420966 k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by
      intro θ hθ
      set θ' : v506607 n → ℂ := fun z => (η k z : ℂ) * θ z with w425588
      have w122402 : w553128 Ω θ' := v943182.w983162 w976298 (hη k).1.contDiffOn hθ
      have w794449 : ∀ y, DifferentiableAt ℝ θ y := fun y => hθ.1.differentiable (by simp) y
      have w153140 : ∀ y, DifferentiableAt ℝ (fun z => (η k z : ℂ)) y := fun y =>
        (hη k).1.differentiable (by simp) y
      have w450383 : ∀ y v, v809484 θ' y v = η k y * v809484 θ y v + θ y * v809484 (fun z => (η k z : ℂ)) y v := by
        intro y v
        have : fderiv ℝ θ' y = (η k y : ℂ) • fderiv ℝ θ y + θ y • fderiv ℝ (fun z => (η k z : ℂ)) y :=
          fderiv_mul (w153140 y) (w794449 y)
        simp only [v809484, this, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have E : ∀ y, (Real.exp (-ψ y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
          (Real.exp (-(φ y - ψ y)) : ℂ) := fun y => by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
      set w439279 : v506607 n → ℂ := fun y => ∑ j, α y j * (θ y * w958949 k y j * (Real.exp (-(φ y - ψ y)) : ℂ))
        with hBf
      have hsum : ∀ y (c : ℂ), ∑ j, α y j * (θ y * w958949 k y j * c) = (∑ j, α y j * w958949 k y j) * (θ y * c) :=
        fun y c => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      have w058720 : ∀ y, (∑ j, w139060 k y j * v809484 θ y (w984732 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
          (∑ j, α y j * v809484 θ' y (w984732 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) - w439279 y := by
        intro y
        have h1 : ∑ j, α y j * v809484 θ' y (w984732 j) =
            ∑ j, w139060 k y j * v809484 θ y (w984732 j) + (∑ j, α y j * w958949 k y j) * θ y := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by
            simp only [w450383, w031867, w916435, Pi.smul_apply, smul_eq_mul]; ring
        rw [h1]; simp only [hBf, hsum]; ring
      have w596892 : ∀ y, w420966 k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
          t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) - w439279 y := by
        intro y
        simp only [hBf, w256465, w425588, hsum, ← E y]
        ring
      have hcomp : ∀ f : v506607 n → ℂ, ContinuousOn f Ω → ∀ {c : v506607 n → ℂ} (hc : Continuous c),
          (∀ y ∉ tsupport θ, c y = 0) → ∀ j, Integrable (fun y => α y j * (c y * f y)) (volume.restrict Ω) :=
        fun f hf c hc hc0 j => w283710 w605668 hθ.2.1 hθ.2.2 (w098946 j)
          (w := fun y => φ y - ψ y) (hφ.continuousOn.sub hψ.continuousOn) (w466088 j)
          (hc.continuousOn.mul hf) (fun y hy => by simp [hc0 y hy])
      have hBi : Integrable w439279 (volume.restrict Ω) := by
        refine integrable_finsetSum _ fun j _ => ?_
        have := hcomp _ w275355 (c := fun y => θ y * w958949 k y j) ((hθ.1.continuous).mul (w290937 k j))
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]) j
        simpa [mul_assoc] using this
      have w908940 : Integrable (fun y => (∑ j, α y j * v809484 θ' y (w984732 j)) * (Real.exp (-(φ y - ψ y)) : ℂ))
          (volume.restrict Ω) := by
        simp only [Finset.sum_mul]
        refine integrable_finsetSum _ fun j _ => ?_
        have hc : Continuous fun y => v809484 θ' y (w984732 j) := by
          have := w122402.1.continuous_fderiv (by simp); simp only [v809484]; fun_prop
        have := w283710 w605668 w122402.2.1 w122402.2.2 (w098946 j)
          (w := fun y => φ y - ψ y) (hφ.continuousOn.sub hψ.continuousOn) (w466088 j)
          (hc.continuousOn.mul w275355) (fun y hy => by simp [v809484, w144641 hy])
        simpa [mul_assoc] using this
      have hTi : Integrable (fun y => t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ)) (volume.restrict Ω) := by
        have := w283710 w605668 w122402.2.1 w122402.2.2 ht
          (w := fun y => φ y - 2 * ψ y) (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)) w433601
          (w122402.1.continuous.continuousOn.mul w456334) (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
        simpa [mul_assoc] using this
      calc ∫ y, (∑ j, w139060 k y j * v809484 θ y (w984732 j)) * (Real.exp (-(φ y - ψ y)) : ℂ)
          = ∫ y in Ω, (∑ j, w139060 k y j * v809484 θ y (w984732 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              simp [(w307406 k y (hoff y hy)).1]).symm
        _ = ∫ y in Ω, ((∑ j, α y j * v809484 θ' y (w984732 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) - w439279 y) := by
            simp_rw [w058720]
        _ = ∫ y in Ω, (t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) - w439279 y) := by
            rw [integral_sub w908940 hBi, integral_sub hTi hBi, hT θ' w122402]
        _ = ∫ y in Ω, w420966 k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by simp_rw [w596892]
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              simp [(w307406 k y (hoff y hy)).2.1]
    have w988464 : ∀ θ, w553128 Ω θ → ∀ j l, ∫ y, w910879 k j l y * θ y =
        -∫ y, (w139060 k y l * w117638 θ y (w984732 j) - w139060 k y j * w117638 θ y (w984732 l)) := by
      intro θ hθ j l
      set θ' : v506607 n → ℂ := fun z => (η k z : ℂ) * θ z with w425588
      have w122402 : w553128 Ω θ' := v943182.w983162 w976298 (hη k).1.contDiffOn hθ
      have w794449 : ∀ y, DifferentiableAt ℝ θ y := fun y => hθ.1.differentiable (by simp) y
      have w153140 : ∀ y, DifferentiableAt ℝ (fun z => (η k z : ℂ)) y := fun y =>
        (hη k).1.differentiable (by simp) y
      have hdb : ∀ y v, w117638 θ' y v = η k y * w117638 θ y v + θ y * w117638 (fun z => (η k z : ℂ)) y v := by
        intro y v
        have : fderiv ℝ θ' y = (η k y : ℂ) • fderiv ℝ θ y + θ y • fderiv ℝ (fun z => (η k z : ℂ)) y :=
          fderiv_mul (w153140 y) (w794449 y)
        simp only [w117638, this, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have w857491 : ∀ y, α y l * w117638 θ' y (w984732 j) - α y j * w117638 θ' y (w984732 l) =
          (w139060 k y l * w117638 θ y (w984732 j) - w139060 k y j * w117638 θ y (w984732 l)) + w910879 k j l y * θ y := by
        intro y; simp only [hdb, w031867, w369475, w868870, Pi.smul_apply, smul_eq_mul]; ring
      have w792277 : ∀ i, Continuous fun y => w117638 θ y (w984732 i) := fun i => by
        have := hθ.1.continuous_fderiv (by simp); simp only [w117638]; fun_prop
      have w528013 : Continuous fun y => (η k y : ℂ) := Complex.continuous_ofReal.comp (w887682 k).continuous
      have hP1 : ∀ a b, Integrable (fun y => w139060 k y a * w117638 θ y (w984732 b)) (volume.restrict Ω) := by
        intro a b
        have := w283710 w605668 hθ.2.1 hθ.2.2 (w098946 a) (w := fun y => φ y - ψ y)
          (hφ.continuousOn.sub hψ.continuousOn) (w466088 a) ((w528013.mul (w792277 b)).continuousOn)
          (fun y hy => by simp [w117638, w144641 hy])
        refine this.congr (ae_of_all _ fun y => ?_)
        show α y a * ((η k y : ℂ) * w117638 θ y (w984732 b)) = ((η k y : ℂ) • α y) a * w117638 θ y (w984732 b)
        rw [Pi.smul_apply, smul_eq_mul]; ring
      have w146387 : ∀ a b, Integrable (fun y => α y a * w190959 k y b * θ y) (volume.restrict Ω) := by
        intro a b
        have := w283710 w605668 hθ.2.1 hθ.2.2 (w098946 a) (w := fun y => φ y - ψ y)
          (hφ.continuousOn.sub hψ.continuousOn) (w466088 a) (((w104231 k b).mul hθ.1.continuous).continuousOn)
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
        refine this.congr (ae_of_all _ fun y => ?_)
        show α y a * (w190959 k y b * θ y) = α y a * w190959 k y b * θ y
        ring
      have hPi : Integrable (fun y => w139060 k y l * w117638 θ y (w984732 j) - w139060 k y j * w117638 θ y (w984732 l))
          (volume.restrict Ω) := (hP1 l j).sub (hP1 j l)
      have hQi : Integrable (fun y => w910879 k j l y * θ y) (volume.restrict Ω) :=
        ((w146387 l j).sub (w146387 j l)).congr (ae_of_all _ fun y => by
          show α y l * w190959 k y j * θ y - α y j * w190959 k y l * θ y = (α y l * w190959 k y j - α y j * w190959 k y l) * θ y
          ring)
      have h0 := hS θ' w122402 j l
      simp_rw [w857491] at h0
      rw [integral_add hPi hQi] at h0
      have e1 : ∫ y in Ω, w910879 k j l y * θ y = ∫ y, w910879 k j l y * θ y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          simp [(w307406 k y (hoff y hy)).2.2 j l]
      have e2 : ∫ y in Ω, (w139060 k y l * w117638 θ y (w984732 j) - w139060 k y j * w117638 θ y (w984732 l)) =
          ∫ y, (w139060 k y l * w117638 θ y (w984732 j) - w139060 k y j * w117638 θ y (w984732 l)) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          simp [(w307406 k y (hoff y hy)).1]
      rw [← e1, ← e2]
      linear_combination h0
    have key := w832708.w519053 hW w976298 w835066 hφ₀ hφ hψ w052155 hC w166039 (hη K) hK (w139060 k) (w420966 k) (w910879 k)
      (w127178 _ (w967706 k) fun y hy => (w307406 k y (hoff y hy)).1)
      (w127178 _ (w376781 k) fun y hy => (w307406 k y (hoff y hy)).2.1)
      (fun j l => w127178 _ (w277888 k j l) fun y hy => (w307406 k y (hoff y hy)).2.2 j l)
      (fun y hy => (w307406 k y hy).1) (fun y hy => (w307406 k y hy).2.1) (fun y hy j l => (w307406 k y hy).2.2 j l)
      (hfin k (fun y => w142498 (w139060 k y)) (fun y => φ y - ψ y)
        (fun y => ENNReal.ofReal (w142498 (α y) * Real.exp (-(φ y - ψ y))))
        (hφ.continuousOn.sub hψ.continuousOn) (fun y hy => by simp [(w307406 k y hy).1, w142498])
        (fun y => by unfold w142498; positivity)
        (fun y _ => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (w000168 k y) (Real.exp_pos _).le))
        w264644)
      (hfin k (fun y => ‖w420966 k y‖ ^ 2) (fun y => φ y - 2 * ψ y) _
        (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn))
        (fun y hy => by simp [(w307406 k y hy).2.1]) (fun y => by positivity) (hbt k) w112793)
      (fun j l => hfin k (fun y => ‖w910879 k j l y‖ ^ 2) φ _ hφ.continuousOn
        (fun y hy => by simp [(w307406 k y hy).2.2 j l]) (fun y => by positivity) (hbg k j l) w048693)
      w630199 w988464
    have toΩ : ∀ f : v506607 n → ENNReal, (∀ y ∉ w779472, f y = 0) → ∫⁻ y, f y = ∫⁻ y in Ω, f y :=
      fun f hf => (setLIntegral_eq_of_support_subset fun y hy => by
        by_contra h; exact hy (hf y fun h' => h (w166039 h'))).symm
    rw [toΩ _ (fun y hy => by simp [(w307406 k y hy).1, w292380]),
      toΩ _ (fun y hy => by simp [(w307406 k y hy).2.1])] at key
    have w904121 : ∀ j l, ∫⁻ y, ENNReal.ofReal (‖w910879 k j l y‖ ^ 2 * Real.exp (-φ y)) =
        ∫⁻ y in Ω, ENNReal.ofReal (‖w910879 k j l y‖ ^ 2 * Real.exp (-φ y)) := fun j l =>
      toΩ _ (fun y hy => by simp [(w307406 k y hy).2.2 j l])
    simp only [w904121] at key
    exact key
  have w352156 : ∫⁻ y in Ω, ENNReal.ofReal (w292380 φ₀ y (α y) * Real.exp (-φ y)) ≤
      liminf (fun k => ∫⁻ y in Ω, ENNReal.ofReal (w292380 φ₀ y (w139060 k y) * Real.exp (-φ y))) atTop := by
    have hm : ∀ k, AEMeasurable (fun y => ENNReal.ofReal (w292380 φ₀ y (w139060 k y) * Real.exp (-φ y)))
        (volume.restrict Ω) := by
      intro k
      have w967706 : AEStronglyMeasurable (w139060 k) (volume.restrict Ω) :=
        ((Complex.continuous_ofReal.comp (w887682 k).continuous).aestronglyMeasurable).smul hα
      have := (w484573 w976298 w835066 w967706).mul (Real.continuous_exp.comp_aestronglyMeasurable w584886.neg)
      exact ENNReal.measurable_ofReal.comp_aemeasurable this.aemeasurable
    calc _ = ∫⁻ y in Ω, liminf (fun k => ENNReal.ofReal (w292380 φ₀ y (w139060 k y) * Real.exp (-φ y))) atTop := by
          refine lintegral_congr_ae (ae_restrict_of_forall_mem w605668 fun y hy => ?_)
          refine (Tendsto.liminf_eq ?_).symm
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [ev y hy] with k hk
          simp [w031867, hk.1]
      _ ≤ _ := lintegral_liminf_le' hm
  have w731659 : Tendsto (fun k => ∫⁻ y in Ω, ENNReal.ofReal (‖w420966 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))))
      atTop (𝓝 (v296260 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ))) := by
    rw [w205684]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (w142498 (α y) * Real.exp (-(φ y - ψ y)))) ?_ ?_ ?_ ?_
    · intro k
      refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
      exact ((w376781 k).norm.pow 2).mul
        (Real.continuous_exp.comp_aestronglyMeasurable (w584886.sub (w680730.const_mul 2)).neg)
    · intro k
      refine ae_restrict_of_forall_mem w605668 fun y hy => ?_
      exact hbt k y hy
    · exact w112793
    · refine ae_restrict_of_forall_mem w605668 fun y hy => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev y hy] with k hk
      simp [w256465, w916435, v809484, hk.1, hk.2]
  have w912357 : ∀ j l, Tendsto (fun k => ∫⁻ y in Ω, ENNReal.ofReal (‖w910879 k j l y‖ ^ 2 * Real.exp (-φ y)))
      atTop (𝓝 0) := by
    intro j l
    have h0 : (0 : ENNReal) = ∫⁻ y in Ω, (0 : ENNReal) := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (w142498 (α y) * Real.exp (-(φ y - ψ y)))) ?_ ?_ ?_ ?_
    · intro k
      refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
      refine ((AEStronglyMeasurable.sub ?_ ?_).norm.pow 2).mul
        (Real.continuous_exp.comp_aestronglyMeasurable w584886.neg)
      · exact (w098946 l).mul (w104231 k j).aestronglyMeasurable
      · exact (w098946 j).mul (w104231 k l).aestronglyMeasurable
    · intro k
      refine ae_restrict_of_forall_mem w605668 fun y hy => ?_
      exact hbg k j l y hy
    · exact w048693
    · refine ae_restrict_of_forall_mem w605668 fun y hy => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev y hy] with k hk
      simp [w369475, w868870, w117638, hk.2]
  have lim : Tendsto (fun k => 2 * (∫⁻ y in Ω, ENNReal.ofReal (‖w420966 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖w910879 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop
      (𝓝 (2 * v296260 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ))) := by
    have h1 := ENNReal.Tendsto.const_mul w731659 (Or.inr (by norm_num : (2 : ENNReal) ≠ ⊤))
    have h2 : Tendsto (fun k => (∑ j, ∑ l, ∫⁻ y in Ω,
        ENNReal.ofReal (‖w910879 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
        tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun l _ => w912357 j l
      simp only [Finset.sum_const_zero] at this
      simp_rw [div_eq_mul_inv]
      simpa using ENNReal.Tendsto.mul_const this (Or.inr (by simp))
    simpa using h1.add h2
  calc _ ≤ _ := w352156
    _ ≤ liminf (fun k => 2 * (∫⁻ y in Ω, ENNReal.ofReal (‖w420966 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖w910879 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop :=
      liminf_le_liminf (Eventually.of_forall step)
    _ = _ := lim.liminf_eq

end w439130.w772194.w922196
