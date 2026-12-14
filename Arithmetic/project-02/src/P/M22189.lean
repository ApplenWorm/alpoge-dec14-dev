import P.M25671

noncomputable section
namespace w439130.w893729.w052580
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory w285463
open scoped ENNReal NNReal TensorProduct

namespace w345655
variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

def v668546 (σ : E →+* ℂ) (t w a : K) (R : ℝ) (T : ℂ) : ℝ≥0∞ :=
  ∑' χ : {χ : v106995 K σ // χ.1 t = T}, ‖χ.1.1 w‖ₑ ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1.1 a)

lemma w749038 (w537204 : w566097) (hK : w199692 E K) (σ : E →+* ℂ) (d : Derivation E K K) (t : K)
    (ht : Transcendental E t) (hD : ∀ u, D E K u = d u • D E K t) (a : K) (R : ℝ) :
    Measurable (v668546 σ t (d a) a R) ∧ ∫⁻ T, v668546 σ t (d a) a R T < ⊤ := by
  by_cases hda : d a = 0
  · have h0 : v668546 σ t (d a) a R = 0 := by
      funext T; simp [v668546, hda]
    rw [h0]; exact ⟨measurable_zero, by simp⟩
  · obtain ⟨hmeas, hle⟩ := w537204.w079076 E K hK σ t a (d a) ((Metric.closedBall (0 : ℂ) R).indicator 1)
      (v668546 σ t (d a) a R) ht hda (hD a) (measurable_one.indicator measurableSet_closedBall) (fun T => rfl)
    refine ⟨hmeas, hle.trans_lt ?_⟩
    rw [lintegral_indicator_one measurableSet_closedBall]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_closedBall_lt_top

lemma w446075 (w537204 : w566097) (hK : w199692 E K) (σ : E →+* ℂ) (d : Derivation E K K) (t : K) (m : ℕ)
    (ht : Transcendental E t) (hD : ∀ u, D E K u = d u • D E K t) (hm : 0 < m) (φ : K)
    (hφ : ∀ W : ValuationSubring K, Over E W → φ • v440608 E m (D E K t) ∈ w108540 E m (W : Set K))
    (u : K) (hu : Transcendental E u) :
    ∃ (G : v106995 K σ → ℝ≥0∞) (F : ℂ → ℝ≥0∞), Measurable F ∧ ∫⁻ T, F T < ⊤ ∧
      (∀ T, ∑' χ : {χ : v106995 K σ // χ.1 t = T}, G χ.1 = F T) ∧
      ∀ χ : v106995 K σ, ‖χ.1 u‖ ≤ 1 → ‖χ.1 φ‖ₑ ^ (2 / m : ℝ) ≤ G χ := by
  obtain ⟨c, hc⟩ := w667821 w537204 hK d t m hD φ hφ u hu
  obtain ⟨C, R, hC, hbound⟩ := v705769 σ d m hm φ u c.support (fun i => (i : K)) (fun i => (c i : K))
    (fun i _ => i.2) (fun i _ => (c i).2) hc
  have hw := fun i : v911682 E u => w749038 w537204 hK σ d t ht hD (i : K) R
  refine ⟨fun χ => C * ∑ i ∈ c.support,
      ‖χ.1 (d (i : K))‖ₑ ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1 (i : K)),
    fun T => C * ∑ i ∈ c.support, v668546 σ t (d (i : K)) (i : K) R T, ?_, ?_, ?_, hbound⟩
  · exact (Finset.measurable_sum _ fun i _ => (hw i).1).const_mul C
  · rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => (hw i).1),
      lintegral_finsetSum _ (fun i _ => (hw i).1)]
    exact ENNReal.mul_lt_top hC (ENNReal.sum_lt_top.2 fun i _ => (hw i).2)
  · intro T
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
    rfl

end w345655

open w345655 in
theorem w345655 : w484258 := by
  intro w537204 E K _ _ _ _ hK d t m ht w110546 hD hm σ φ hφ
  have hti : Transcendental E t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.1 h)
  obtain ⟨w979360, w459039, w203289, hI1, hs1, hb1⟩ := w446075 w537204 hK σ d t m ht hD hm φ hφ t ht
  obtain ⟨G2, w367924, w392273, hI2, w344415, hb2⟩ := w446075 w537204 hK σ d t m ht hD hm φ hφ t⁻¹ hti
  have w167635 : ∀ T, (∑' χ : {χ : v106995 K σ // χ.1 t = T}, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ)) ≤ w459039 T + w367924 T := by
    intro T
    rw [← hs1, ← w344415, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun χ => ?_
    rcases le_or_gt ‖χ.1.1 t‖ 1 with h | h
    · exact (hb1 χ.1 h).trans le_self_add
    · have h' : ‖χ.1.1 t⁻¹‖ ≤ 1 := by
        rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ h.le
      exact (hb2 χ.1 h').trans le_add_self
  calc w588337 σ m φ t = ∫⁻ T : ℂ, ∑' χ : {χ : v106995 K σ // χ.1 t = T}, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := rfl
    _ ≤ ∫⁻ T, w459039 T + w367924 T := lintegral_mono w167635
    _ = (∫⁻ T, w459039 T) + ∫⁻ T, w367924 T := lintegral_add_left w203289 _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hI1, hI2⟩

end w439130.w893729.w052580
