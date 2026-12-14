module
public import P.M95462
public import P.M51629
public import P.M29024
public import P.M70446
public import P.M28180

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w812913
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime]

theorem w001316 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (c : ℝ≥0) : w849085 n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · simp [hz m hm']

theorem w515749 {i n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 i a) (h : i ≤ n) : w849085 n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (h.trans hm)⟩

theorem w955577 : (w099946 p).real Set.univ = Real.log p := by
  have h2 : (Measure.map Real.log (w099946 p)) Set.univ = (w099946 p) Set.univ := by
    rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  rw [w910652.w134305, Measure.restrict_apply_univ, Real.volume_Ico, zero_add, sub_zero] at h2
  rw [measureReal_def, ← h2,
    ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

theorem w175445 {f g : ℝ → ℝ≥0} {F G : ℝ} (hf : ∀ μ, (f μ : ℝ) ≤ F) (hg : ∀ μ, (g μ : ℝ) ≤ G)
    (hF : 0 ≤ F) : w025060 p f g ≤ F * G * Real.log p := by
  have := w478601.w059650 (p := p)
  have h := norm_integral_le_of_norm_le_const (μ := w099946 p) (f := fun μ => (f μ : ℝ) * g μ) (C := F * G)
    (Filter.Eventually.of_forall fun μ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (hf μ) (hg μ) (by positivity) hF)
  rw [w955577, Real.norm_eq_abs] at h
  unfold w025060
  exact (le_abs_self _).trans h

theorem w751783 {n : ℕ} {f g : ℕ → ℝ → ℝ≥0} {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ m, ∀ μ ∈ v383305 p, (f m μ : ℝ) ≤ F) (hg : ∀ m, ∀ μ ∈ v383305 p, (g m μ : ℝ) ≤ G) :
    ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (f m)) (w883580.v036057 p (g m)) ≤ n * (F * G * Real.log p) := by
  have hc : ∀ (u : ℕ → ℝ → ℝ≥0) (U : ℝ), 0 ≤ U → (∀ m, ∀ μ ∈ v383305 p, (u m μ : ℝ) ≤ U) →
      ∀ m μ, (w883580.v036057 p (u m) μ : ℝ) ≤ U := by
    intro u U hU hu m μ
    by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ]; exact hu m μ hμ
    · simp only [w883580.v036057, Set.indicator_of_notMem hμ, NNReal.coe_zero]; exact hU
  calc _ ≤ ∑ m ∈ Finset.range n, F * G * Real.log p :=
        Finset.sum_le_sum fun m _ => w175445 (hc f F hF hf m) (hc g G hG hg m) hF
    _ = n * (F * G * Real.log p) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem w789969 (c : ℝ≥0) (f g : ℝ → ℝ≥0) :
    w025060 p (w883580.v036057 p (c • f)) g = c * w025060 p (w883580.v036057 p f) g := by
  unfold w025060
  rw [← integral_const_mul]
  congr 1; funext μ
  by_cases hμ : μ ∈ v383305 p <;> simp [w883580.v036057, hμ, mul_assoc]

theorem w792968 (n : ℕ) (c : ℝ≥0) (a b C : ℕ → ℝ → ℝ≥0) :
    v376252 p n (c • a + c • b) C = c * v376252 p n (fun i μ => a i μ + b i μ) C := by
  unfold v376252
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (c • a + c • b) i = c • fun μ => a i μ + b i μ := by funext μ; simp [mul_add]
  rw [this, w789969]

theorem w589730 {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (w513270 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) :
    w025060 p (w883580.v036057 p (f + g)) (w883580.v036057 p h) =
      w025060 p (w883580.v036057 p f) (w883580.v036057 p h) + w025060 p (w883580.v036057 p g) (w883580.v036057 p h) := by
  have := w478601.w059650 (p := p)
  obtain ⟨w260298, w081617⟩ := w513270
  have hI : ∀ u : ℝ → ℝ≥0, Measurable u → (∃ B : ℝ≥0, ∀ μ, u μ ≤ B) →
      Integrable (fun μ => (w883580.v036057 p u μ : ℝ) * w883580.v036057 p h μ) (w099946 p) := by
    rintro u hu ⟨B, hB⟩
    refine Integrable.of_bound (((hu.indicator w196528).coe_nnreal_real).mul
      ((hh.indicator w196528).coe_nnreal_real)).aestronglyMeasurable ((B : ℝ) * w260298)
      (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (NNReal.coe_le_coe.2 ((Set.indicator_le_self _ _ μ).trans (hB μ)))
      (NNReal.coe_le_coe.2 ((Set.indicator_le_self _ _ μ).trans (w081617 μ))) (by positivity) (by positivity)
  unfold w025060
  rw [← integral_add (hI f hf hfb) (hI g hg hgb)]
  congr 1; funext μ
  by_cases hμ : μ ∈ v383305 p <;> simp [w883580.v036057, hμ, add_mul]

theorem w457041 {f f' g : ℝ → ℝ≥0} (h : ∀ μ ∈ v383305 p, f μ * g μ = f' μ * g μ) :
    w025060 p (w883580.v036057 p f) (w883580.v036057 p g) = w025060 p (w883580.v036057 p f') (w883580.v036057 p g) := by
  unfold w025060; congr 1; funext μ
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [w883580.v036057, hμ]

theorem w618145 (hw : w356041) {f g : ℝ → ℝ≥0} (hfg : ∀ μ ∈ v383305 p, g μ ≤ f μ) :
    w025060 p (w883580.v036057 p (fun μ => f μ - g μ)) (w883580.v036057 p w008687) = ∫ μ in v383305 p, ((f μ : ℝ) - g μ) * μ ∂w099946 p := by
  unfold w025060
  rw [← integral_indicator w196528]
  congr 1; funext μ
  by_cases hμ : μ ∈ v383305 p
  · have h1 := (w150995 hw hμ).1
    simp only [w883580.v036057, Set.indicator_of_mem hμ, w008687, NNReal.coe_sub (hfg μ hμ),
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ μ)]
  · simp [w883580.v036057, hμ]

theorem w483432 {n : ℕ} {E₁ E₂ L L' : w131897 → ZMod (p ^ n)} {v : OnePoint (ZMod p)}
    (hE : w369767 (v908891 E₁ E₂)) (hF : w999350 E₁ E₂ v L L') : w369767 (v908891 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact w352282.w374796 hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

theorem w056492 {n : ℕ} {L L' : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 L L')) : w369767 L := h.v206528

theorem w742937 {n : ℕ} {L L' : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 L L')) : w369767 L' := h.snd

theorem w449268 {W : w630197 p} {N : Finset (OnePoint (ZMod p))} {z z' : OnePoint (w702044 p) → W.M.F} {ξ : w250134 p W.M}
    (h : ∀ v ∈ N, z (v343061 (K := w702044 p) p v) = z' (v343061 (K := w702044 p) p v)) :
    w628217.w943908 (N.map (v343061 (K := w702044 p) p)) z ξ = w628217.w943908 (N.map (v343061 (K := w702044 p) p)) z' ξ := by
  unfold w628217.w943908
  rw [Finset.sum_map, Finset.sum_map, Finset.sum_congr rfl fun v w573381 => by rw [h v w573381]]

end w883580.w812913
