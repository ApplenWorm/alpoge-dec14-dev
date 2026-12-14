module
public import P.M76381

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w307353
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {E₁ E₂ : w131897 → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem w944457 {U : Set ℝ} {f : ℝ → ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (h : ∀ μ ∈ U, (f μ : ℝ) ≤ t) :
    ((⨅ μ : U, f μ : ℝ≥0) : ℝ) ≤ t := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨μ, hμ⟩⟩
  · rw [NNReal.iInf_empty]
    simpa using ht
  · exact (NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U))).trans (h μ hμ)

omit [Fact p.Prime] in
theorem w827499 {U : Set ℝ} {f : ℝ → ℝ≥0} {μ : ℝ} (hμ : μ ∈ U) : (⨅ μ : U, f μ : ℝ≥0) ≤ f μ :=
  ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U)

theorem w574661 : IsFiniteMeasure (w099946 p) := by
  constructor
  unfold w099946
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]

theorem w814450 {f : ℝ → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ μ, |f μ| ≤ B) :
    Integrable f (w099946 p) :=
  haveI := w574661 (p := p)
  (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => by rw [Real.norm_eq_abs]; exact hB μ)

theorem w216736 {U : Set ℝ} (hU : MeasurableSet U) {lo δ' : ℝ} (hlo : 0 < lo) (w472162 : 0 ≤ δ')
    (w930454 : U ⊆ Set.Icc lo ((1 + δ') * lo)) {r : ℝ} (hr : 0 ≤ r) :
    r * w254600 p (w868153 U) * (1 - δ') ≤ r / ((1 + δ') * lo) * w025060 p (w868153 U) (w868153 U) ∧
      r / ((1 + δ') * lo) * w025060 p (w868153 U) (w868153 U) ≤ r * w254600 p (w868153 U) := by
  have hhi : 0 < (1 + δ') * lo := by positivity
  have hg : Measurable fun μ => (w868153 U μ : ℝ) := (measurable_real_toNNReal.indicator hU).coe_nnreal_real
  have hb : ∀ μ, (w868153 U μ : ℝ) ≤ (1 + δ') * lo := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [w868153, Set.indicator_of_mem hμ]
      rw [Real.coe_toNNReal _ (by linarith [(w930454 hμ).1])]
      exact (w930454 hμ).2
    · simp only [w868153, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      exact hhi.le
  have hI1 : Integrable (fun μ => (w868153 U μ : ℝ)) (w099946 p) :=
    w814450 hg _ fun μ => by rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact hb μ
  have hI2 : Integrable (fun μ => (w868153 U μ : ℝ) * w868153 U μ) (w099946 p) :=
    w814450 (hg.mul hg) (((1 + δ') * lo) * ((1 + δ') * lo)) fun μ => by
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      exact mul_le_mul (hb μ) (hb μ) (NNReal.coe_nonneg _) hhi.le
  have e1 : r * w254600 p (w868153 U) * (1 - δ') = ∫ μ, r * (w868153 U μ : ℝ) * (1 - δ') ∂w099946 p := by
    rw [integral_mul_const, integral_const_mul]
    rfl
  have e2 : r / ((1 + δ') * lo) * w025060 p (w868153 U) (w868153 U) =
      ∫ μ, r / ((1 + δ') * lo) * ((w868153 U μ : ℝ) * w868153 U μ) ∂w099946 p := by
    rw [integral_const_mul]
    rfl
  have w694113 : r * w254600 p (w868153 U) = ∫ μ, r * (w868153 U μ : ℝ) ∂w099946 p := by
    rw [integral_const_mul]
    rfl
  rw [e1, e2, w694113]
  constructor
  · refine integral_mono ((hI1.const_mul r).mul_const _) (hI2.const_mul _) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [w868153, Set.indicator_of_mem hμ]
      have w031484 := (w930454 hμ).1
      rw [Real.coe_toNNReal _ (by linarith)]
      have h1 : (1 - δ') * ((1 + δ') * lo) ≤ μ := by nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
      rw [div_mul_eq_mul_div, le_div_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [w868153, Set.indicator_of_notMem hμ]
  · refine integral_mono (hI2.const_mul _) (hI1.const_mul r) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [w868153, Set.indicator_of_mem hμ]
      have w031484 := (w930454 hμ).1
      have w410829 := (w930454 hμ).2
      rw [Real.coe_toNNReal _ (by linarith)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left w410829 (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [w868153, Set.indicator_of_notMem hμ]

theorem w402096 (hW : w356041) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : w369767 (v908891 E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {lo δ' : ℝ} (hlo : 0 < lo)
    (w472162 : 0 ≤ δ') (w930454 : U ⊆ Set.Icc lo ((1 + δ') * lo)) {m : ℕ} (hm : m < n) {v : OnePoint (ZMod p)}
    (w573381 : v ∉ N') {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0}
    (ha : w849085 n a) (hc : w849085 n c) {w551051 : ℝ → ℝ≥0} (w718045 : ∀ μ ∈ U, (w551051 μ : ℝ) ≤ μ)
    (w549761 : ∀ μ ∈ U, c m μ + w551051 μ ≤ a m μ)
    (w875129 : (∃ t : ℝ≥0, ∀ μ ∈ v383305 p, w551051 μ ≤ t ∧ t ≤ a (n - 1) μ) ∨
      ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) :
    v376252 p n (a + c) (w398937 m (w868153 U)) + w025060 p (w883580.v036057 p (c m)) (w868153 U) +
        ((⨅ μ : U, w551051 μ : ℝ≥0) : ℝ) * w254600 p (w868153 U) *
          (1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ') ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (w255659 S n a L ⊞₂ w255659 S n c L') (w045069 S n N' U m E₁ E₂) := by
  set r : ℝ≥0 := ⨅ μ : U, w551051 μ with w125413
  set hi : ℝ := (1 + δ') * lo with w770214
  have hhi : 0 < hi := by positivity
  have w475534 : lo ≤ hi := by nlinarith
  have w937713 : (r : ℝ) ≤ hi := w944457 hhi.le fun μ hμ => (w718045 μ hμ).trans (w930454 hμ).2
  have hℓ : 0 ≤ w254600 p (w868153 U) := integral_nonneg fun μ => NNReal.coe_nonneg _
  have w570431 : 0 ≤ (r : ℝ) * w254600 p (w868153 U) := mul_nonneg r.coe_nonneg hℓ
  have hn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have hε : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  rcases w875129 with ⟨t, ht⟩ | hint
  · have hra : ∀ μ ∈ v383305 p, r ≤ a (n - 1) μ := by
      intro μ hμ
      refine le_trans ?_ (ht μ hμ).2
      have h := w944457 (U := U) (f := w551051) t.coe_nonneg fun μ' hμ' =>
        NNReal.coe_le_coe.2 (ht μ' (hUI hμ')).1
      exact_mod_cast h
    have w652731 : ∀ μ ∈ U, c m μ + r ≤ a m μ := fun μ hμ =>
      (add_le_add le_rfl (w827499 (f := w551051) hμ)).trans (w549761 μ hμ)
    refine le_trans ?_ (w620739 S hW hU hUI hlo w930454 hm hk hE w573381 hF ha hc w937713 hra w652731)
    have h1 : 0 ≤ 1 - lo / hi := by
      rw [sub_nonneg, div_le_one hhi]
      exact w475534
    have h2 : 1 - lo / hi ≤ δ' := by
      rw [sub_le_comm, le_div_iff₀ hhi]
      nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
    have key : 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' ≤
        1 - 3 * (N'.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * m + 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 3 - (2 * m + 1)) w472162,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 2 - 3) hε]
    nlinarith [mul_le_mul_of_nonneg_left key w570431]
  · set θ : ℝ≥0 := r / hi.toNNReal with w394272
    have w103763 : (θ : ℝ) = r / hi := by
      rw [w394272, NNReal.coe_div, Real.coe_toNNReal _ hhi.le]
    have hθ : θ ≤ 1 := by
      rw [← NNReal.coe_le_coe, w103763, NNReal.coe_one, div_le_one hhi]
      exact w937713
    have w236188 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ := by
      intro μ hμ
      have w031484 := (w930454 hμ).1
      have w410829 := (w930454 hμ).2
      have h1 : θ * μ.toNNReal ≤ r := by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, w103763, Real.coe_toNNReal _ (by linarith)]
        rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
        exact mul_le_mul_of_nonneg_left w410829 r.coe_nonneg
      exact h1.trans ((w827499 hμ).trans (le_tsub_of_add_le_left (w549761 μ hμ)))
    refine le_trans ?_ (w207470 S hW hU hUI hlo w930454 hm hk hE w573381 hF ha hc hint hθ w236188)
    obtain ⟨hX1, hX2⟩ := w216736 (p := p) hU hlo w472162 w930454 r.coe_nonneg
    rw [← w770214, ← w103763] at hX1 hX2
    set F : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ with w408452
    have w203289 : F ≤ 1 := by nlinarith
    have hd : 0 ≤ (r : ℝ) * w254600 p (w868153 U) * ((2 * n + 3) * δ') := mul_nonneg w570431 (by positivity)
    have e : (r : ℝ) * w254600 p (w868153 U) * (F - (2 * n + 3) * δ') =
        (r : ℝ) * w254600 p (w868153 U) * F - (r : ℝ) * w254600 p (w868153 U) * ((2 * n + 3) * δ') := by ring
    rw [e]
    by_cases hF0 : 0 ≤ F
    · have h3 := mul_le_mul_of_nonneg_right hX1 hF0
      have h4 : (r : ℝ) * w254600 p (w868153 U) * δ' * F ≤ (r : ℝ) * w254600 p (w868153 U) * δ' :=
        mul_le_of_le_one_right (mul_nonneg w570431 w472162) w203289
      have h5 : (r : ℝ) * w254600 p (w868153 U) * δ' ≤ (r : ℝ) * w254600 p (w868153 U) * ((2 * n + 3) * δ') :=
        mul_le_mul_of_nonneg_left (by nlinarith) w570431
      nlinarith
    · have h3 := mul_le_mul_of_nonpos_right hX2 (le_of_lt (not_le.1 hF0))
      nlinarith

end w883580.Cone.w307353
