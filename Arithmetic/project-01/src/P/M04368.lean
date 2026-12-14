import Mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ENNReal

namespace w675311.w833941

variable {n : ℕ}

def T (n : ℕ) : (Fin (n + 1) → ℂ) →L[ℂ] Fin n → ℂ := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

theorem w938039 (s : ℂ) (ξ : Fin n → ℂ) : T n (Fin.cons s ξ) = ξ := funext fun i => Fin.cons_succ (α := fun _ => ℂ) s ξ i

theorem v227210 (f : (Fin (n + 1) → ℂ) → ℝ≥0∞) :
    ∫⁻ q, f q = ∫⁻ z : (Fin n → ℂ) × ℂ, f (Fin.cons z.2 z.1) ∂(volume.prod volume) := by
  rw [← ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm _).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) f, Measure.volume_eq_prod, ← lintegral_prod_swap]
  refine lintegral_congr fun z => congrArg f ?_
  exact Fin.insertNth_zero' z.2 z.1

theorem low {Ω : Set (Fin (n + 1) → ℂ)} (o : IsOpen Ω) {f : (Fin (n + 1) → ℂ) → ℝ≥0∞} (m : Measurable (Ω.indicator f))
    {U : Set (Fin n → ℂ)} (w121314 : IsOpen U) {k : (Fin n → ℂ) → ℝ≥0∞} (h : ∀ ξ ∈ U, ∃ (c : ℂ) (ρ : ℝ) (u : ℂ → ℝ≥0∞),
      (∀ s ∈ ball c ρ, Fin.cons s ξ ∈ Ω ∧ u s = f (Fin.cons s ξ)) ∧ k ξ ≤ ∫⁻ s in ball c ρ, u s) :
    ∫⁻ ξ in U, k ξ ≤ ∫⁻ q in Ω, f q := by
  have c : Continuous fun z : (Fin n → ℂ) × ℂ => (Fin.cons z.2 z.1 : Fin (n + 1) → ℂ) :=
    Continuous.finCons (A := fun _ => ℂ) continuous_snd continuous_fst
  rw [← lintegral_indicator o.measurableSet, v227210, lintegral_prod _ (m.fun_comp c.measurable).aemeasurable]
  refine (setLIntegral_mono' w121314.measurableSet fun ξ u => ?_).trans (setLIntegral_le_lintegral _ _)
  obtain ⟨c, ρ, v, h1, h2⟩ := h ξ u
  refine h2.trans ((setLIntegral_mono' measurableSet_ball fun s p => ?_).trans (setLIntegral_le_lintegral _ _))
  exact ((h1 s p).2.trans (indicator_of_mem (h1 s p).1 f).symm).le

theorem up {Ω : Set (Fin (n + 1) → ℂ)} (o : IsOpen Ω) {f : (Fin (n + 1) → ℂ) → ℝ≥0∞} {B : Set (Fin n → ℂ)} (w453553 : IsOpen B)
    {k : (Fin n → ℂ) → ℝ≥0∞} {c : (Fin n → ℂ) → ℂ} {K : NNReal}
    (h : ∀ q ∈ Ω, f q ≠ 0 → T n q ∈ B ∧ ‖q 0 - c (T n q)‖ ≤ 1 ∧ f q ≤ K * k (T n q)) :
    ∫⁻ q in Ω, f q ≤ (NNReal.pi * K : NNReal) * ∫⁻ ξ in B, k ξ := by
  rw [← lintegral_indicator o.measurableSet, v227210, ← lintegral_indicator w453553.measurableSet,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (lintegral_prod_le _).trans (lintegral_mono fun ξ => ?_)
  refine (lintegral_mono (g := (closedBall (c ξ) 1).indicator fun _ => K * B.indicator k ξ) fun s => ?_).trans ?_
  · by_cases m : (Fin.cons s ξ : Fin (n + 1) → ℂ) ∈ Ω
    · by_cases z : f (Fin.cons s ξ) = 0
      · exact ((indicator_of_mem m f).trans z).trans_le zero_le
      obtain ⟨h1, h2, h3⟩ := h _ m z
      rw [w938039] at h1 h2 h3
      rw [indicator_of_mem (a := s) (mem_closedBall_iff_norm.2 h2), indicator_of_mem h1]
      exact (indicator_of_mem m f).trans_le h3
    · exact (indicator_of_notMem m f).trans_le zero_le
  · rw [lintegral_indicator_const measurableSet_closedBall, Complex.volume_closedBall, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.coe_mul, mul_comm, mul_assoc]

theorem pre (c : ℂ) {ρ : ℝ} (h : 0 < ρ) : (fun z : Fin 1 → ℂ => z 0) ⁻¹' ball c ρ = ball (fun _ => c) ρ := by
  ext z
  rw [mem_preimage, mem_ball, mem_ball, dist_pi_lt_iff h, Fin.forall_fin_one]

theorem w739387 {u : ℂ → ℝ} {c : ℂ} {γ e : ℝ} (w331914 : 0 < γ) (e0 : 0 ≤ e)
    (h : ENNReal.ofReal (u c) * volume (ball (fun _ : Fin 1 => c) √γ) ≤
      ∫⁻ z in ball (fun _ : Fin 1 => c) √γ, ENNReal.ofReal (u (z 0))) :
    ENNReal.ofReal (γ * u c * e) ≤ ∫⁻ s in ball c √γ, ENNReal.ofReal (u s * e) := by
  have p := volume_preserving_funUnique (Fin 1) ℂ
  have e1 : ∫⁻ z in (fun z : Fin 1 → ℂ => z 0) ⁻¹' ball c √γ, ENNReal.ofReal (u (z 0)) = ∫⁻ s in ball c √γ, ENNReal.ofReal (u s) :=
    p.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _) (fun s => ENNReal.ofReal (u s)) _
  have e2 : volume ((fun z : Fin 1 → ℂ => z 0) ⁻¹' ball c √γ) = volume (ball c √γ) := p.measure_preimage_equiv _
  rw [← pre c (Real.sqrt_pos.2 w331914), e1, e2, Complex.volume_ball, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt w331914.le] at h
  simp only [ENNReal.ofReal_mul' e0]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul w331914.le, mul_comm (ENNReal.ofReal γ)]
  refine mul_le_mul' (le_trans (mul_le_mul' le_rfl ?_) h) le_rfl
  refine le_mul_of_one_le_right' (ENNReal.one_le_coe_iff.2 ?_)
  exact (show (1 : ℝ) ≤ Real.pi from one_le_two.trans Real.two_le_pi)

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem w011172 {w : Y → ℝ} {U : Set Y} {f : X → Y} (h : UpperSemicontinuousOn w U) (c : Continuous f) :
    UpperSemicontinuousOn (w ∘ f) (f ⁻¹' U) := fun x m y l =>
  (c.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage f U)).eventually (h (f x) m y l)

theorem w730099 {W : X → ℝ} {Ω : Set X} (h : ∀ q ∈ Ω, ∃ V ∈ 𝓝 q, ∃ W', UpperSemicontinuousOn W' V ∧ W =ᶠ[𝓝 q] W') :
    UpperSemicontinuousOn W Ω := fun q m y l => by
  obtain ⟨V, v, W', u, e⟩ := h q m
  have := u q (mem_of_mem_nhds v) y (e.self_of_nhds.symm.trans_lt l)
  rw [nhdsWithin_eq_nhds.2 v] at this
  exact ((e.and this).mono fun _ p => p.1.trans_lt p.2).filter_mono nhdsWithin_le_nhds

theorem w766448 [MeasurableSpace X] [BorelSpace X] {Ω : Set X} (o : IsOpen Ω) {u W φ : X → ℝ} (hu : ContinuousOn u Ω)
    (hW : UpperSemicontinuousOn W Ω) (hφ : ContinuousOn φ Ω) :
    Measurable (Ω.indicator fun q => ENNReal.ofReal (u q * Real.exp (-(W + φ) q))) := by
  have w : UpperSemicontinuous fun q : Ω => W q := by
    have := w011172 hW (continuous_subtype_val (p := (· ∈ Ω)))
    rwa [Subtype.coe_preimage_self, upperSemicontinuousOn_univ_iff] at this
  refine measurable_of_restrict_of_restrict_compl o.measurableSet ?_ ?_
  · have : Measurable fun q : Ω => ENNReal.ofReal (u q * Real.exp (-(W q + φ q))) :=
      (hu.domRestrict.measurable.mul (w.measurable.add hφ.domRestrict.measurable).neg.exp).ennreal_ofReal
    convert this using 1
    exact funext fun q => indicator_of_mem q.2 _
  · convert measurable_const (a := (0 : ℝ≥0∞)) using 1
    exact funext fun q => indicator_of_notMem q.2 _
end

theorem v015092 (a b : Fin n → ℂ) : ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem w533624 (a b : Fin n → ℂ) : ‖star a ⬝ᵥ b‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := by
  simpa only [Pi.star_apply, norm_star, dotProduct] using v015092 (star a) b

theorem w942729 (L : (Fin n → ℂ) →L[ℝ] ℂ) (c : ℂ) (v : Fin n → ℂ) : L (c • v) = c.re * L v + c.im * L (I • v) := by
  have : c • v = c.re • v + c.im • I • v := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, re_add_im]
  rw [this, map_add, map_smul, map_smul, real_smul, real_smul]

theorem v034485 (L : (Fin n → ℂ) →L[ℝ] ℂ) (v : Fin n → ℂ) : ‖(L v + I * L (I • v)) / 2‖ ^ 2 ≤
    (∑ j, ‖(L (Pi.single j 1) + I * L (I • Pi.single j 1)) / 2‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := by
  have e : ∀ u : Fin n → ℂ, L u = ∑ j, L (u j • Pi.single j 1) := fun u => by
    rw [← map_sum, ← pi_eq_sum_univ']
  have : (L v + I * L (I • v)) / 2 = ∑ j, (L (Pi.single j 1) + I * L (I • Pi.single j 1)) / 2 * star (v j) := by
    rw [e v, e (I • v), Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have s : star (v j) = (v j).re - (v j).im * I := Complex.ext (by simp) (by simp)
    rw [w942729 L (v j), w942729 L ((I • v) j), s]
    simp only [Pi.smul_apply, smul_eq_mul, I_mul_re, I_mul_im, ofReal_neg]
    linear_combination ((v j).im * L (I • Pi.single j 1) / 2) * I_mul_I
  rw [this]
  simpa only [norm_star] using v015092 (fun j => (L (Pi.single j 1) + I * L (I • Pi.single j 1)) / 2) fun j => star (v j)

theorem w349983 (l : ℝ) {x : ℝ} (h : 0 ≤ x) : ContDiffAt ℝ 2 (fun x => l * Real.log (1 + x)) x ∧
    deriv (fun x => l * Real.log (1 + x)) x = l / (1 + x) ∧ deriv (deriv fun x => l * Real.log (1 + x)) x = -l / (1 + x) ^ 2 := by
  have d : ∀ x : ℝ, -1 < x → deriv (fun x => l * Real.log (1 + x)) x = l / (1 + x) := fun x p => by
    have := ((((hasDerivAt_id x).const_add 1).log (by simp only [id]; linarith)).const_mul l).deriv
    rw [mul_one_div] at this
    exact this
  have z : 1 + x ≠ 0 := by linarith
  refine ⟨contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).log z), d x (by linarith), ?_⟩
  rw [EventuallyEq.deriv_eq ((eventually_gt_nhds (by linarith : -1 < x)).mono d)]
  have := ((hasDerivAt_const x l).fun_div ((hasDerivAt_id x).const_add 1) z).deriv
  rw [zero_mul, mul_one, zero_sub] at this
  exact this

theorem v952775 {l N V S : ℝ} (hl : 1 ≤ l) (hN : 0 ≤ N) (hV : 0 ≤ V) (h : S ≤ N * V) :
    V ≤ (1 + N) ^ 2 * (l / (1 + N) * V + -l / (1 + N) ^ 2 * S) := by
  have : (1 + N) ^ 2 * (l / (1 + N) * V + -l / (1 + N) ^ 2 * S) = l * (V + (N * V - S)) := by
    field_simp
    ring
  rw [this]
  nlinarith

theorem w599928 : ContDiff ℝ ∞ fun v : Fin n → ℂ => ∑ i, ‖v i‖ ^ 2 := ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℂ

theorem w981958 : ContDiff ℝ ∞ (T n) := ((T n).restrictScalars ℝ).contDiff

theorem w215553 (l : ℝ) (y : Fin n → ℂ) : ContDiff ℝ ∞ fun q => l * Real.log (1 + ∑ i, ‖(T n q - y) i‖ ^ 2) :=
  contDiff_const.mul ((contDiff_const.add (w599928.comp (w981958.sub contDiff_const))).log fun _ =>
    (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)).ne')

theorem v460242 {g : (Fin n → ℂ) → ℂ} (h : ContDiff ℝ ∞ g) (q v : Fin (n + 1) → ℂ) : fderiv ℝ (g ∘ T n) q v = fderiv ℝ g (T n q) (T n v) :=
  DFunLike.congr_fun ((h.differentiable (by simp) (T n q)).hasFDerivAt.comp q ((T n).restrictScalars ℝ).hasFDerivAt).fderiv v

theorem w930378 {g : (Fin n → ℂ) → ℂ} (h : ContDiff ℝ ∞ g) (e : Fin n → Fin n → ℂ) :
    Continuous fun ξ => ∑ j, ‖(fderiv ℝ g ξ (e j) + I * fderiv ℝ g ξ (I • e j)) / 2‖ ^ 2 := by
  have := h.continuous_fderiv (by simp)
  fun_prop

theorem w595411 {g : (Fin n → ℂ) → ℂ} (e : Fin n → Fin n → ℂ) {ξ : Fin n → ℂ} (h : ξ ∉ tsupport g) :
    ∑ j, ‖(fderiv ℝ g ξ (e j) + I * fderiv ℝ g ξ (I • e j)) / 2‖ ^ 2 = 0 := by
  simp [(notMem_tsupport_iff_eventuallyEq.1 h).fderiv_eq]

theorem w236842 {ξ y : Fin n → ℂ} {r : ℝ} (h : ξ ∈ ball y r) : (1 + ∑ i, ‖(ξ - y) i‖ ^ 2) ^ 2 ≤ (1 + n * r ^ 2) ^ 2 := by
  have : ∑ i, ‖(ξ - y) i‖ ^ 2 ≤ ∑ _i : Fin n, r ^ 2 := Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans (mem_ball_iff_norm.1 h).le) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

end w675311.w833941
