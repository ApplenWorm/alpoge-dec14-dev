module
public import P.M39226

@[expose] public section

noncomputable section
namespace w883580.v088177

open MeasureTheory Set
open scoped ENNReal

def depth (m c μ : ℝ) : ℝ := (volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < w507505 m v μ}).toReal

def w675089 (m c μ : ℝ) : Set ℝ := {v : ℝ | 0 < v ∧ ENNReal.ofReal c < w507505 m v μ}

theorem w612759 (m v : ℝ) {μ : ℝ} (hμ : μ ≤ 0) : w507505 m v μ = 0 := by
  have h : μ / 2 ≤ 0 := by linarith
  simp [w507505, Set.Ioo_eq_empty_of_le h]

theorem w191410 {m μ : ℝ} (c : ℝ) (hμ : μ ≤ 0) : w675089 m c μ = ∅ := by
  ext v
  simp [w675089, w612759 m v hμ]

theorem w113589 {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    w675089 m c μ ⊆ Ioo 0 (m * min μ 1 / 8) := by
  rintro v ⟨w961853, hlt⟩
  refine ⟨w961853, ?_⟩
  by_contra w112245
  push_neg at w112245
  have w376869 : m * min μ 1 ≤ 8 * v := by linarith
  rw [w725284 hm hμ w376869] at hlt
  simp at hlt

theorem w381396 {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    volume (w675089 m c μ) ≤ ENNReal.ofReal (m * min μ 1 / 8) := by
  calc volume (w675089 m c μ) ≤ volume (Ioo 0 (m * min μ 1 / 8)) :=
        measure_mono (w113589 hm hμ)
    _ = ENNReal.ofReal (m * min μ 1 / 8) := by rw [Real.volume_Ioo, sub_zero]

theorem w661925 {m : ℝ} (hm : 0 < m) (c μ : ℝ) : volume (w675089 m c μ) ≠ ⊤ := by
  rcases le_or_gt μ 0 with h | h
  · simp [w191410 c h]
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (w381396 hm h)

theorem v468783 {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) : depth m c μ ≤ m * min μ 1 / 8 := by
  have hM : 0 ≤ m * min μ 1 / 8 :=
    div_nonneg (mul_nonneg hm.le (le_min hμ.le zero_le_one)) (by norm_num)
  calc depth m c μ = (volume (w675089 m c μ)).toReal := rfl
    _ ≤ (ENNReal.ofReal (m * min μ 1 / 8)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (w381396 hm hμ)
    _ = m * min μ 1 / 8 := ENNReal.toReal_ofReal hM

theorem w584586 {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c) : Monotone (depth m c) := by
  intro μ μ' h
  show (volume (w675089 m c μ)).toReal ≤ (volume (w675089 m c μ')).toReal
  rcases le_or_gt μ 0 with h0 | h0
  · rw [w191410 c h0]
    simp
  · refine ENNReal.toReal_mono (w661925 hm c μ') (measure_mono ?_)
    rintro v ⟨w573381, hlt⟩
    exact ⟨w573381, lt_of_lt_of_le hlt (w540950 m v h)⟩

theorem w818531 {m : ℝ} (hm : 0 < m) (μ : ℝ) : Antitone fun c : ℝ => depth m c μ := by
  intro c c' h
  show (volume (w675089 m c' μ)).toReal ≤ (volume (w675089 m c μ)).toReal
  refine ENNReal.toReal_mono (w661925 hm c μ) (measure_mono ?_)
  rintro v ⟨w573381, hlt⟩
  exact ⟨w573381, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hlt⟩

theorem w817580 {m c μ v : ℝ} (hm : 0 < m) (w573381 : 0 < v) (h : v < depth m c μ) :
    ENNReal.ofReal c < w507505 m v μ := by
  by_contra hle
  push_neg at hle
  have hsub : w675089 m c μ ⊆ Ioo 0 v := by
    rintro w ⟨hw, hlt⟩
    refine ⟨hw, ?_⟩
    by_contra hwv
    push_neg at hwv
    exact lt_irrefl _ (lt_of_lt_of_le hlt ((w024078 hm hwv μ).trans hle))
  have hle' : depth m c μ ≤ v := by
    calc depth m c μ = (volume (w675089 m c μ)).toReal := rfl
      _ ≤ (volume (Ioo (0 : ℝ) v)).toReal := ENNReal.toReal_mono (by simp) (measure_mono hsub)
      _ = v := by rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal w573381.le]
  linarith

theorem w031182 {m c μ v : ℝ} (hm : 0 < m) (w573381 : 0 < v)
    (h : ENNReal.ofReal c < w507505 m v μ) : v ≤ depth m c μ := by
  have hsub : Ioc 0 v ⊆ w675089 m c μ := by
    rintro w ⟨hw, hwv⟩
    exact ⟨hw, lt_of_lt_of_le h (w024078 hm hwv μ)⟩
  calc v = (volume (Ioc (0 : ℝ) v)).toReal := by
        rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal w573381.le]
    _ ≤ (volume (w675089 m c μ)).toReal :=
        ENNReal.toReal_mono (w661925 hm c μ) (measure_mono hsub)
    _ = depth m c μ := rfl

end w883580.v088177
