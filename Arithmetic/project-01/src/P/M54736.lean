import P.M83125
set_option autoImplicit false

noncomputable section
open Filter Topology MeasureTheory w341306
open scoped ENNReal NNReal
namespace w675311.w409229

theorem w322785 {ι κ : Type} [Fintype ι] [Fintype κ] (D : ℕ → Set ((ι → ℂ) × (κ → ℂ))) (f : ℕ → (ι → ℂ) × (κ → ℂ) → ℝ≥0∞)
    (w401937 : ∀ i, MeasurableSet (D i)) (cf : ∀ i, ContinuousOn (f i) (D i)) :
    ∫⁻ w, ∑' i, ∫⁻ z in {z | (w, z) ∈ D i}, f i (w, z) = ∑' i, ∫⁻ q in D i, f i q := by
  have am : ∀ i, AEMeasurable ((D i).indicator (f i)) ((volume : Measure (ι → ℂ)).prod (volume : Measure (κ → ℂ))) :=
    fun i => (aemeasurable_indicator_iff (w401937 i)).2 ((cf i).aemeasurable (w401937 i))
  have e : ∀ i w, ∫⁻ z in {z | (w, z) ∈ D i}, f i (w, z) = ∫⁻ z, (D i).indicator (f i) (w, z) := fun i w =>
    (lintegral_indicator (measurable_prodMk_left (w401937 i)) _).symm
  simp only [e]
  rw [lintegral_tsum fun i => (am i).lintegral_prod_right']
  refine tsum_congr fun i => ?_
  rw [← lintegral_indicator (w401937 i), Measure.volume_eq_prod, lintegral_prod _ (am i)]

theorem v714144 {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s) {f : X → ℝ}
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, f y = f x) {x y : X} (hx : x ∈ s) (hy : y ∈ s) : f x = f y :=
  hs.induction₂' (fun a b => f a = f b) (fun a m => ((h a m).filter_mono nhdsWithin_le_nhds).mono fun _ e => ⟨e.symm, e⟩)
    (fun _ _ _ _ _ _ => Eq.trans) hx hy

theorem v479243 {Ψ w306442 : ℂ → ℝ} {κ κ' : ℝ} (h : v788731 Ψ 0 κ) (e : ∀ᶠ t in 𝓝 0, Ψ t = w306442 t) (l : κ' ≤ κ) :
    v788731 w306442 0 κ' := by
  obtain ⟨g, C, a, b, c⟩ := h
  refine ⟨g, C, a, b.trans e.self_of_nhds, (c.and e).mono fun t h => le_trans ?_ (h.1.trans_eq h.2)⟩
  gcongr

theorem low {m : ℕ} {a b : Fin m → ℂ} (h : ∀ i, ‖a i - b i‖ ≤ 1 / 2) :
    (1 + ‖b‖) / 2 ≤ 1 + ∑ i, ‖a i‖ ^ 2 ∧ ∀ i, ‖a i‖ ≤ 2 * (1 + ‖b‖) := by
  have s0 : 0 ≤ ∑ i, ‖a i‖ ^ 2 := by positivity
  refine ⟨?_, fun i => ?_⟩
  · have : ‖b‖ ≤ 1 + 2 * ∑ i, ‖a i‖ ^ 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have h1 := Finset.single_le_sum (f := fun i => ‖a i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have h2 := norm_sub_norm_le (b i) (a i)
      rw [norm_sub_rev] at h2
      nlinarith [h i, sq_nonneg (‖a i‖ - 1 / 2), sq_nonneg ‖a i‖]
    linarith
  · linarith [norm_sub_norm_le (a i) (b i), h i, norm_le_pi_norm b i, norm_nonneg b]

theorem w570589 {B₁ B₀ R : ℝ} (c₁ c : ℕ) (h1 : 1 ≤ B₁) (hR : 1 ≤ R) : 0 < (B₁ * (1 + |B₀| * 2 ^ c) * R ^ (c₁ + c))⁻¹ ∧
    (B₁ * (1 + |B₀| * 2 ^ c) * R ^ (c₁ + c))⁻¹ ≤ (B₁ * R ^ c₁)⁻¹ ∧
    (B₀ * (2 * R) ^ c) ^ 2 * (B₁ * (1 + |B₀| * 2 ^ c) * R ^ (c₁ + c))⁻¹ ^ 2 ≤ 1 := by
  have a0 : 0 ≤ |B₀| * 2 ^ c := by positivity
  refine ⟨by positivity, inv_anti₀ (by positivity) ?_, ?_⟩
  · exact mul_le_mul (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right a0))
      (pow_le_pow_right₀ hR (Nat.le_add_right _ _)) (by positivity) (by positivity)
  · rw [inv_pow, mul_inv_le_iff₀ (by positivity), one_mul, ← sq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * R) ^ c),
      mul_pow 2, ← mul_assoc]
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul ?_ (pow_le_pow_right₀ hR (Nat.le_add_left _ _)) (by positivity)
      (by positivity)) 2
    nlinarith

theorem v952775 {v C B₂ R s : ℝ} {M : ℝ≥0} {I : ℝ≥0∞} {p c : ℕ} (v0 : 0 ≤ v) (w858269 : 0 < B₂) (hR : 1 ≤ R)
    (h1 : ENNReal.ofReal (v * (B₂ * R ^ c)⁻¹ ^ (2 * p)) ≤ ENNReal.ofReal C * I)
    (h2 : I * ENNReal.ofReal ((R / 2) ^ (c * (2 * p) + 2)) ≤ M) (h3 : s ≤ (1 + p) * R ^ 2) :
    v * s ≤ (1 + p) * (|C| * M * B₂ ^ (2 * p) * 2 ^ (c * (2 * p) + 2)) := by
  have a : ENNReal.ofReal (v * (B₂ * R ^ c)⁻¹ ^ (2 * p) * (R / 2) ^ (c * (2 * p) + 2)) ≤ ENNReal.ofReal (|C| * M) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg C), ENNReal.ofReal_coe_nnreal]
    refine (mul_le_mul_left h1 _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self C)) h2
  have b := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 a
  have e : v * (B₂ * R ^ c)⁻¹ ^ (2 * p) * (R / 2) ^ (c * (2 * p) + 2) =
      v * R ^ 2 / (B₂ ^ (2 * p) * 2 ^ (c * (2 * p) + 2)) := by
    rw [inv_pow, mul_pow, div_pow, pow_add R, pow_mul R]
    field_simp
  rw [e, div_le_iff₀ (by positivity), ← mul_assoc] at b
  refine (mul_le_mul_of_nonneg_left h3 v0).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left b (by positivity)

end w675311.w409229
