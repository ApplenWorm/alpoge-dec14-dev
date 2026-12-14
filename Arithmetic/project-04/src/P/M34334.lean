import P.M05259
import P.M28784

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace w439130.w705092.Cone
open v746865

theorem w349067 : w985981 := by
  intro h n N X _ U T θ κ a hU hT hθ hκ hE ε hε
  refine h.cover n N X U T (fun x => Real.exp (κ x - ε * θ x)) hU hT
    (hκ.sub (continuousOn_const.mul hθ)).rexp fun γ => ?_
  obtain ⟨C₀, hC₀⟩ := (hE γ).1
  obtain ⟨C₁, hC₁⟩ := (hE γ).2
  have hsub : (T γ).v202846 ⊆ ball (T γ).c (2 * (T γ).r) := fun ζ hζ => hζ.1
  have hopen : IsOpen (T γ).v202846 :=
    isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  set K : ℝ := Real.exp C₁ * Real.exp (ε * C₀) with hK
  have hK0 : 0 ≤ K := by positivity
  have w167635 : ∀ ζ ∈ (T γ).v202846, Real.exp (κ ((T γ).ι ζ) - ε * θ ((T γ).ι ζ)) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2 ≤
      K * ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖v516291 (a γ) ζ‖ ^ 2) := by
    intro ζ hζ
    obtain ⟨w713276, hb⟩ := hC₁ ζ hζ
    obtain ⟨w513829, w138407⟩ := div_ne_zero_iff.mp w713276
    obtain ⟨hpne, w511358⟩ := hC₀ ζ hζ
    beta_reduce at w713276 hb hpne w511358
    have hp : ∏ i, ζ i ^ a γ i ≠ 0 := fun h0 => hpne (by rw [h0, inv_zero])
    have hpn : 0 < ‖∏ i, ζ i ^ a γ i‖ ^ 2 := pow_pos (norm_pos_iff.mpr hp) 2
    have w108903 : 0 < ‖(T γ).J ((T γ).ι ζ)‖ := norm_pos_iff.mpr w513829
    have hwn : 0 < ‖v516291 (a γ) ζ‖ := norm_pos_iff.mpr w138407
    have w234528 : Real.exp (κ ((T γ).ι ζ)) ≤ Real.exp C₁ * ‖(T γ).J ((T γ).ι ζ) / v516291 (a γ) ζ‖ ^ 2 := by
      rw [← Real.exp_log (show 0 < ‖(T γ).J ((T γ).ι ζ) / v516291 (a γ) ζ‖ ^ 2 by positivity), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).2])
    have w463900 : Real.log (‖(∏ i, ζ i ^ a γ i)⁻¹‖ ^ 2) = -Real.log (‖∏ i, ζ i ^ a γ i‖ ^ 2) := by
      rw [norm_inv, inv_pow, Real.log_inv]
    have w785965 : Real.exp (-(ε * θ ((T γ).ι ζ))) ≤ Real.exp (ε * C₀) * (‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε := by
      rw [Real.rpow_def_of_pos hpn, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 := (abs_le.mp w511358).1
      rw [w463900] at h1
      have h2 : -θ ((T γ).ι ζ) ≤ C₀ + Real.log (‖∏ i, ζ i ^ a γ i‖ ^ 2) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hε.le
      linarith
    have w354342 : Real.exp (κ ((T γ).ι ζ) - ε * θ ((T γ).ι ζ)) ≤
        Real.exp C₁ * ‖(T γ).J ((T γ).ι ζ) / v516291 (a γ) ζ‖ ^ 2 *
          (Real.exp (ε * C₀) * (‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε) := by
      rw [sub_eq_add_neg, Real.exp_add]
      exact mul_le_mul w234528 w785965 (Real.exp_pos _).le (by positivity)
    rw [div_le_iff₀ (by positivity)]
    refine w354342.trans_eq ?_
    rw [hK, norm_div]
    field_simp
  calc ∫⁻ ζ in (T γ).v202846,
        ENNReal.ofReal (Real.exp (κ ((T γ).ι ζ) - ε * θ ((T γ).ι ζ)) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2)
      ≤ ∫⁻ ζ in (T γ).v202846, ENNReal.ofReal K *
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖v516291 (a γ) ζ‖ ^ 2) :=
        setLIntegral_mono' hopen.measurableSet fun ζ hζ =>
          (ENNReal.ofReal_le_ofReal (w167635 ζ hζ)).trans_eq (ENNReal.ofReal_mul hK0)
    _ ≤ ∫⁻ ζ in ball (T γ).c (2 * (T γ).r), ENNReal.ofReal K *
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖v516291 (a γ) ζ‖ ^ 2) := lintegral_mono_set hsub
    _ = ENNReal.ofReal K * ∫⁻ ζ in ball (T γ).c (2 * (T γ).r),
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖v516291 (a γ) ζ‖ ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.integral n (a γ) (T γ).c (2 * (T γ).r) ε hε)

end w439130.w705092.Cone
