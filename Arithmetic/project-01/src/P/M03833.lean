import P.M83125
import P.M11816

set_option autoImplicit false
namespace w675311.w409699
open Filter Topology w341306
open scoped InnerProductSpace

theorem mul {Ψ w306442 : ℂ → ℝ} {κ κ' : ℝ} (s : v788731 Ψ 0 κ) (s' : v788731 w306442 0 κ') : v788731 (fun t => Ψ t * w306442 t) 0 (κ + κ') := by
  obtain ⟨g, C, a, e, h⟩ := s
  obtain ⟨g', C', a', e', h'⟩ := s'
  refine ⟨fun t => g t + g' t, C + C', a.add a', by simp only [Complex.add_re, Real.exp_add, e, e'], ?_⟩
  filter_upwards [h, h'] with t h h'
  refine le_trans (le_of_eq ?_) (mul_le_mul h h' (Real.exp_nonneg _) ((Real.exp_nonneg _).trans h))
  rw [← Real.exp_add, Complex.add_re]
  congr 1
  ring

theorem pow {Ψ : ℂ → ℝ} {κ : ℝ} (s : v788731 Ψ 0 κ) (n : ℕ) : v788731 (fun t => Ψ t ^ n) 0 (n * κ) := by
  induction n with
  | zero => exact ⟨fun _ => 0, 0, analyticAt_const, by simp, .of_forall fun t => by simp⟩
  | succ n h => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using mul h s

section
variable {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem w891608 (a s : E) : ‖1 + ⟪a, s⟫_ℂ‖ ^ 2 + ‖s - a‖ ^ 2 ≤ (1 + ‖a‖ ^ 2) * (1 + ‖s‖ ^ 2) := by
  have h1 : ‖1 + ⟪a, s⟫_ℂ‖ ^ 2 = 1 + 2 * (⟪a, s⟫_ℂ).re + ‖⟪a, s⟫_ℂ‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  have h2 : ‖a - s‖ ^ 2 = ‖a‖ ^ 2 - 2 * (⟪a, s⟫_ℂ).re + ‖s‖ ^ 2 := norm_sub_sq (𝕜 := ℂ) a s
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) a s) 2
  rw [h1, norm_sub_rev, h2]
  nlinarith

theorem v122109 {s : ℂ → E} {b : E} (a : AnalyticAt ℂ s 0) (d : HasDerivAt s b 0) {κ : ℝ} (w450000 : 0 ≤ κ) (k : 32 * κ * (1 + ‖s 0‖ ^ 2) ^ 2 ≤ ‖b‖ ^ 2) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 ≠ 0 ∧ v788731 (fun t => ‖h t‖ ^ 2 * (1 + ‖s t‖ ^ 2)) 0 κ := by
  have la := w891608 (s 0)
  have w702372 : ‖1 + ⟪s 0, s 0⟫_ℂ‖ = 1 + ‖s 0‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, ← Complex.norm_of_nonneg (r := 1 + ‖s 0‖ ^ 2) (by positivity)]
    congr 1
    simp
  have al : AnalyticAt ℂ (fun t => 1 + ⟪s 0, s t⟫_ℂ) 0 := analyticAt_const.add (((innerSL ℂ (s 0)).analyticAt _).comp a)
  have w314287 : 0 < 1 + ‖s 0‖ ^ 2 := by positivity
  have n0 : 1 + ⟪s 0, s 0⟫_ℂ ≠ 0 := norm_pos_iff.1 (w702372 ▸ w314287)
  have e1 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖b‖ / 2 * ‖t‖ ≤ ‖s t - s 0‖ := by
    rcases eq_or_ne b 0 with rfl | n
    · exact .of_forall fun t => by simp
    filter_upwards [d.isLittleO.def (half_pos (norm_pos_iff.2 n))] with t h
    have := norm_sub_norm_le (t • b) (s t - s 0)
    rw [sub_zero, norm_sub_rev] at h
    rw [norm_smul] at this
    linarith
  have e2 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖1 + ⟪s 0, s t⟫_ℂ‖ < 2 * (1 + ‖s 0‖ ^ 2) := al.continuousAt.norm.eventually_lt continuousAt_const (by rw [w702372]; linarith)
  have w694113 : ∀ᶠ t in 𝓝 (0 : ℂ), κ * ‖t‖ ^ 2 < 1 := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
  refine ⟨fun t => (1 + ⟪s 0, s t⟫_ℂ)⁻¹, al.inv n0, inv_ne_zero n0, fun _ => (Real.log (1 + ‖s 0‖ ^ 2)⁻¹ : ℝ), 0, analyticAt_const, ?_, ?_⟩
  · simp only [Complex.ofReal_re, Real.exp_log (inv_pos.2 w314287), norm_inv, w702372]
    field_simp
  filter_upwards [e1, e2, w694113, al.continuousAt.eventually_ne n0] with t h1 h2 h3 h4
  have h5 := la (s t)
  have w763331 := norm_pos_iff.2 h4
  have x0 : 0 ≤ κ * ‖t‖ ^ 2 := by positivity
  have w911673 := (abs_le.1 (Real.abs_exp_sub_one_le (x := κ * ‖t‖ ^ 2) (by rw [abs_of_nonneg x0]; exact h3.le))).2
  rw [abs_of_nonneg x0] at w911673
  simp only [Complex.ofReal_re, zero_mul, sub_zero, Real.exp_add, Real.exp_log (inv_pos.2 w314287), norm_inv]
  have h7 := pow_le_pow_left₀ (by positivity) h1 2
  have w376869 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w763331.le h2.le 2) x0
  have w004267 := mul_le_mul_of_nonneg_right k (sq_nonneg ‖t‖)
  have w754179 := mul_le_mul_of_nonneg_right w911673 (sq_nonneg ‖1 + ⟪s 0, s t⟫_ℂ‖)
  rw [inv_pow, ← div_eq_inv_mul, ← div_eq_inv_mul, div_le_div_iff₀ w314287 (pow_pos w763331 2)]
  nlinarith

theorem v208596 [CompleteSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] {F : X → E} {y : X} (a : AnalyticAt ℂ F y)
    (i : Function.Injective (fderiv ℂ F y)) : ∃ c > (0 : ℝ), ∀ᶠ z in 𝓝 y, ∀ v : X, ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 ≠ 0 ∧
      v788731 (fun t => ‖h t‖ ^ 2 * (1 + ‖F (z + t • v)‖ ^ 2)) 0 (c * ‖v‖ ^ 2) := by
  obtain ⟨K, K0, hK⟩ := (fderiv ℂ F y).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 i)
  have K1 : (0 : ℝ) < K := K0
  obtain ⟨M, hM⟩ : ∃ M, M = 2 + ‖F y‖ ^ 2 := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have e1 : ∀ᶠ z in 𝓝 y, 1 + ‖F z‖ ^ 2 < M := (continuousAt_const.add (a.continuousAt.norm.pow 2)).eventually_lt continuousAt_const (by simp [hM])
  have e2 : ∀ᶠ z in 𝓝 y, ‖fderiv ℂ F y - fderiv ℂ F z‖ < (2 * K)⁻¹ :=
    (continuousAt_const.sub a.fderiv.continuousAt).norm.eventually_lt continuousAt_const (by simpa using K0)
  refine ⟨(128 * K ^ 2 * M ^ 2)⁻¹, by positivity, ?_⟩
  filter_upwards [e1, e2, a.eventually_analyticAt] with z h1 h2 h3 v
  have l : AnalyticAt ℂ (fun t : ℂ => z + t • v) 0 := by fun_prop
  refine v122109 (s := fun t => F (z + t • v)) (AnalyticAt.comp_of_eq h3 l (by simp)) (h3.differentiableAt.hasFDerivAt.hasLineDerivAt v) (by positivity) ?_
  have h4 : ‖v‖ ≤ K * ‖fderiv ℂ F y v‖ := hK.le_mul_norm (map_zero _) v
  have h5 : ‖fderiv ℂ F y v - fderiv ℂ F z v‖ ≤ (2 * K)⁻¹ * ‖v‖ := (fderiv ℂ F y - fderiv ℂ F z).le_of_opNorm_le h2.le v
  have w911673 := mul_le_mul_of_nonneg_left ((norm_sub_norm_le _ _).trans h5) K1.le
  rw [show (K : ℝ) * ((2 * K : NNReal)⁻¹ * ‖v‖) = ‖v‖ / 2 by push_cast; field_simp] at w911673
  have h7 : ‖v‖ * (1 + ‖F z‖ ^ 2) ≤ 2 * K * ‖fderiv ℂ F z v‖ * M := mul_le_mul (by linarith) h1.le (by positivity) (by positivity)
  have w376869 := pow_le_pow_left₀ (by positivity) h7 2
  simp only [zero_smul, add_zero]
  rw [← div_eq_inv_mul, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem v046139 [TopologicalSpace X] {m ρ : ℕ} {T : X → (Fin m → ℂ) →ₗ[ℂ] E} {y : X} (c : ∀ a b, ContinuousAt (fun y' => ⟪T y' a, T y' b⟫_ℂ) y) {x : X → Fin ρ → E}
    {η : Fin ρ → X → Fin m → ℂ} (h : ∀ a, ContinuousAt (η a) y) (e : ∀ a, ∀ᶠ y' in 𝓝 y, x y' a = T y' (η a y')) : ContinuousAt (fun y' => w923969 (x y')) y := by
  refine w556393.w349824 fun a b => ContinuousAt.congr (f := fun y' => ∑ k, ∑ l, starRingEnd ℂ (η a y' k) * (η b y' l * ⟪T y' (Pi.single k 1), T y' (Pi.single l 1)⟫_ℂ))
    (tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => (Complex.continuous_conj.continuousAt.comp (continuousAt_pi.1 (h a) k)).mul
      ((continuousAt_pi.1 (h b) l).mul (c _ _))) ?_
  filter_upwards [e a, e b] with z h1 h2
  rw [h1, h2]
  conv_rhs => rw [pi_eq_sum_univ' (η a z), pi_eq_sum_univ' (η b z)]
  simp only [map_sum, map_smul, sum_inner, inner_smul_left]
  simp only [inner_sum, inner_smul_right, Finset.mul_sum]
end

theorem w961463 {p : ℕ} {s : (Fin p → ℂ) → Fin p → ℂ} {y : Fin p → ℂ} (a : ∀ i, AnalyticAt ℂ (fun y => s y i) y) (i : ∀ v, (∀ i, fderiv ℂ (fun y => s y i) y v = 0) → v = 0) :
    ∃ c > (0 : ℝ), ∀ᶠ z in 𝓝 y, ∀ v : Fin p → ℂ, ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 ≠ 0 ∧
      v788731 (fun t => ‖h t‖ ^ 2 * (1 + ∑ i, ‖s (z + t • v) i‖ ^ 2)) 0 (c * ‖v‖ ^ 2) := by
  have d := (EuclideanSpace.equiv (Fin p) ℂ).symm.hasFDerivAt.comp y (hasFDerivAt_pi.2 fun i => (a i).differentiableAt.hasFDerivAt)
  have := v208596 (((EuclideanSpace.equiv (Fin p) ℂ).symm.analyticAt _).comp (AnalyticAt.pi a)) (by
    rw [d.fderiv]
    exact (injective_iff_map_eq_zero _).2 fun v e => i v (congrFun ((EuclideanSpace.equiv (Fin p) ℂ).symm.map_eq_zero_iff.1 e)))
  simp only [EuclideanSpace.norm_sq_eq] at this
  exact this

theorem w979631 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} (π : (ι → Fin p) → ℂ) (I : ι → Fin p) : ∑ I', π I' * ∏ i, (Pi.single (I i) 1 : Fin p → ℂ) (I' i) = π I := by
  rw [Finset.sum_eq_single I (fun I' _ n => ?_) fun n => absurd (Finset.mem_univ I) n]
  · simp
  · obtain ⟨i, h⟩ := Function.ne_iff.1 n
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne h 1), mul_zero]

end w675311.w409699
