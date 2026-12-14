module
public import P.M19487
public import P.M32778

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662.w599229

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w651662

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem w928178 (a : ℝ) (e : ℕ) : Measurable (w778375 a e) := by
  unfold w778375
  exact Continuous.measurable (by fun_prop)

theorem w143217 (a : ℝ) (e : ℕ) (μ : ℝ) : 0 ≤ w778375 a e μ := le_max_left _ _

theorem w156151 {a μ : ℝ} (ha : 0 ≤ a) (e : ℕ) (hμ : μ < 0.76 * a) : w778375 a e μ ≤ a := by
  unfold w778375
  have := abs_nonneg (a - e * μ)
  exact max_le ha (by linarith)

theorem w720968 (i : Fin (r + 1)) : w920300.w047857.w687699 r i ≤ r / 2 := by
  unfold w920300.w047857.w687699
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  linarith

theorem w418294 (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (w861882 a B e) := by
  unfold w861882 w118222
  refine (hB.diff ?_).inter ?_
  · exact measurableSet_Ici
  · exact measurableSet_lt (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))

theorem w235003 (a lo : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (w058728 a lo B) := by
  unfold w058728
  refine (MeasurableSet.union ?_ (Finset.measurableSet_biUnion _ fun e _ => w418294 a hB e)).compl
  unfold w118222
  exact measurableSet_Ici

theorem w303855 (L : w325693 p n) : w192414 n (w186447 r L.a L.b L.c) :=
  w920300.w651662.w455554.w548344 L

theorem w561073 (L : w325693 p n) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    w192414 n (w130026 r L.a L.c L.w675108 B e) := by
  obtain ⟨w672386, ⟨w708367, hBc⟩, hca, _⟩ := L.w510227
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have w800715 := w418294 (L.a : ℝ) hB e
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (w708367 + r / 2) + L.a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine Measurable.indicator ?_ w800715
    by_cases hm : m < L.w675108
    · simp only [hm, ↓reduceIte]
      have hc := w672386 m
      have hg := w928178 (L.a : ℝ) e
      fun_prop
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · simp only [w130026, Set.indicator]
    split_ifs with hμ hm
    · apply Real.toNNReal_le_toNNReal
      have w373281 : μ < 0.76 * (L.a : ℝ) := by
        have h := hμ.1.2
        simp only [w118222, Set.mem_setOf_eq, not_le] at h
        exact h
      have hc : (L.c m μ : ℝ) ≤ w708367 := by exact_mod_cast hBc m μ
      have hg0 := w143217 (L.a : ℝ) e μ
      have hg := w156151 ha e w373281
      have h1 : w778375 L.a e μ * w920300.w047857.w687699 r i ≤ w778375 L.a e μ * (r / 2) :=
        mul_le_mul_of_nonneg_left (w720968 i) hg0
      have h2 : w778375 L.a e μ * (r / 2) ≤ L.a * (r / 2) := mul_le_mul_of_nonneg_right hg (by positivity)
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * w708367 := mul_le_mul_of_nonneg_left hc ha
      have h4 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      linarith
    · exact zero_le'
    · exact zero_le'
  · simp only [w130026, Set.indicator]
    split_ifs with hμ h1 h2
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c (m + 1) μ : ℝ) ≤ L.c m μ := by exact_mod_cast hca m μ
      have h3 : (L.a : ℝ) * L.c (m + 1) μ ≤ L.a * L.c m μ := mul_le_mul_of_nonneg_left hc ha
      linarith
    all_goals first
      | exact zero_le'
      | exact le_refl _
      | exact absurd (by omega : m < L.w675108) h2
  · funext μ
    have hD : ¬ m < L.w675108 := by
      have := L.w795644
      omega
    simp [w130026, hD]

theorem w368586 (L : w325693 p n) {B : Set ℝ} (hB : MeasurableSet B) :
    w192414 n (w552469 r L.a L.lo L.b L.c B) := by
  obtain ⟨w367314, _, hba, hbz⟩ := L.w118035
  obtain ⟨w672386, ⟨w708367, hBc⟩, hca, hcz⟩ := L.w510227
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have w220781 := w235003 (L.a : ℝ) L.lo hB
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (w708367 + r)).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine Measurable.indicator ?_ w220781
    have hb := w367314 m
    have hc := w672386 m
    fun_prop
  · simp only [w552469, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c m μ : ℝ) ≤ w708367 := by exact_mod_cast hBc m μ
      have hb1 : (L.b m μ : ℝ) ≤ 1 := by exact_mod_cast L.w478416 m μ
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * w708367 := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b m μ ≤ L.a * r * 1 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      nlinarith
    · exact zero_le'
  · simp only [w552469, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c (m + 1) μ : ℝ) ≤ L.c m μ := by exact_mod_cast hca m μ
      have hb : (L.b (m + 1) μ : ℝ) ≤ L.b m μ := by exact_mod_cast hba m μ
      have h3 : (L.a : ℝ) * L.c (m + 1) μ ≤ L.a * L.c m μ := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b (m + 1) μ ≤ L.a * r * L.b m μ :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg ha hr)
      nlinarith
    · exact le_refl _
  · funext μ
    have w055743 : L.b m = 0 := hbz m (L.w795644.trans hm)
    have hc0 : L.c m = 0 := hcz m (L.w795644.trans hm)
    simp [w552469, w055743, hc0]

end w920300.w651662.w599229
