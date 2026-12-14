module
public import P.M96664

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace w357961.w080701.w711531

def v234420 (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem v234420.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : v234420 ν g m) (le : g' ≤ g) : v234420 ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith : a + g' ≤ a + g))).trans (h a)

theorem w178214 (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν ?_
  ext y
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem v234420.w845034 {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : v234420 ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : v234420 (μ ∗ ν) g m := fun a => by
  rw [w178214]
  exact (lintegral_mono fun x => h _).trans (by simp)

theorem v234420.w855289 {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : v234420 ν (2 * c) m) :
    v234420 (ν ∗ w501368 (c * (1 / 2))) c (m / 2) := fun a => by
  rw [Measure.conv_comm, w178214, w501368, lintegral_smul_measure, lintegral_add_measure,
    lintegral_dirac, lintegral_dirac]
  have e1 : a - -(c * (1 / 2)) = a - c * (1 / 2) + c := by ring
  have e2 : a - c * (1 / 2) + c + c = a - c * (1 / 2) + 2 * c := by ring
  have hb := h (a - c * (1 / 2))
  rw [← e2, ← Ico_union_Ico_eq_Ico (show a - c * (1 / 2) ≤ a - c * (1 / 2) + c by linarith)
      (show a - c * (1 / 2) + c ≤ a - c * (1 / 2) + c + c by linarith),
    measure_union Ico_disjoint_Ico_same measurableSet_Ico] at hb
  rw [e1]
  refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right hb 2)
  simp only [smul_eq_mul, one_div, ENNReal.div_eq_inv_mul]

def w550154 (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => w550154 c n ∗ w501368 (c n * (1 / 2))

instance w611565 (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (w550154 c n)
  | 0 => by rw [w550154]; infer_instance
  | n + 1 => by have := w611565 c n; rw [w550154]; infer_instance

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (w517091 : ∀ n, 2 * c (n + 1) ≤ c n)
include pos w517091

theorem w877357 (n : ℕ) : v234420 (w550154 c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => intro a; rw [pow_zero]; exact prob_le_one
  | succ n ih =>
    rw [pow_succ, ← div_eq_mul_inv]
    exact (ih.w855289 (pos n)).mono (w517091 n)

theorem w049456 {n m : ℕ} (h : n ≤ m) : v234420 (w550154 c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact w877357 pos w517091 n
  | succ m _ ih =>
    show v234420 (w550154 c m ∗ w501368 (c m * (1 / 2))) _ _
    rw [Measure.conv_comm]
    exact ih.w845034 _
end w357961.w080701.w711531
