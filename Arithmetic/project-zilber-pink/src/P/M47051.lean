module
public import P.M37276

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w643795
open w357961 w357961.w080701 w357961.w560388 w903466

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ}

theorem w533796 (hUI : U ⊆ v383305 p) : w883580.v036057 p (w868153 U) = w868153 U := by
  funext μ
  by_cases hμ : μ ∈ U
  · simp [w883580.v036057, Set.indicator_of_mem (hUI hμ)]
  · simp [w883580.v036057, w868153, Set.indicator_apply, hμ]

theorem w221163 (c : ℝ≥0) (γ : ℝ → ℝ≥0) : w883580.v036057 p (c • γ) = c • w883580.v036057 p γ := by
  funext μ
  by_cases hμ : μ ∈ v383305 p <;> simp [w883580.v036057, Set.indicator_apply, hμ]

theorem w571191 (a b : ℝ≥0) (γ γ' : ℝ → ℝ≥0) : w025060 p (a • γ) (b • γ') = a * b * w025060 p γ γ' := by
  unfold w025060
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem w357135 (hUI : U ⊆ v383305 p) (n : ℕ) {f g : ℕ → ℝ → ℝ≥0} (cf cg : ℕ → ℝ≥0) (hf : ∀ i, f i = cf i • w868153 U)
    (hg : ∀ i, g i = cg i • w868153 U) :
    v376252 p n f g = (∑ i ∈ Finset.range n, (cf i * cg i : ℝ)) * w025060 p (w868153 U) (w868153 U) := by
  unfold v376252
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf, hg, w221163, w221163, w533796 hUI, w571191]

theorem w754806 (A B : ℝ) {m n : ℕ} (hm : m < n) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  obtain ⟨t, rfl⟩ : ∃ t, n = m + 1 + t := ⟨n - m - 1, by omega⟩
  induction t with
  | zero =>
    rw [Nat.add_zero, Finset.sum_range_succ, if_neg (lt_irrefl m), if_pos rfl]
    have : ∑ i ∈ Finset.range m, (if i < m then A else if i = m then B else 0) = ∑ _i ∈ Finset.range m, A :=
      Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.1 hi)
    rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  | succ t ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, ih (by omega), if_neg (by omega), if_neg (by omega), add_zero]

theorem w935520 (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) :
    Measurable (w868153 U) ∧ ∀ μ, w868153 U μ ≤ (p : ℝ≥0) := by
  refine ⟨measurable_real_toNNReal.indicator hU, fun μ => ?_⟩
  by_cases hμ : μ ∈ U
  · have h := (hUI hμ).2
    simp only [w868153, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    push_cast
    linarith
  · simp [w868153, hμ]

theorem w253841 (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (cf : ℕ → ℝ≥0)
    (hf : ∀ i, f i = cf i • w868153 U) (hc1 : ∀ i, cf i ≤ 1) (w554030 : ∀ i, cf (i + 1) ≤ cf i)
    (hz : ∀ i, n ≤ i → cf i = 0) : w849085 n f := by
  obtain ⟨hmeas, w700477⟩ := w935520 hU hUI
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · rw [hf]; exact hmeas.const_smul _
  · rw [hf, Pi.smul_apply, smul_eq_mul]
    calc cf i * w868153 U μ ≤ 1 * p := mul_le_mul (hc1 i) (w700477 μ) (by positivity) zero_le_one
      _ = p := one_mul _
  · rw [hf, hf, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (w554030 i) (by positivity)
  · rw [hf, hz i hi, zero_smul]

theorem w327766 {m n : ℕ} (hm : m < n) (x₀ x₁ y₀ y₁ : ℝ≥0) :
    ∑ i ∈ Finset.range n, (((if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) : ℝ) *
      ((if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) : ℝ)) = m * ((x₀ : ℝ) * y₀) + (x₁ : ℝ) * y₁ := by
  rw [← w754806 ((x₀ : ℝ) * y₀) ((x₁ : ℝ) * y₁) hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem w873089 (m : ℕ) (i : ℕ) :
    w398937 (m + 1) (w868153 U) i = (if i < m then 1 else if i = m then 1 else 0 : ℝ≥0) • w868153 U := by
  unfold w398937
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h, Nat.lt_succ_of_lt h]
  · simp
  · simp [not_lt.2 h.le, h.ne', show ¬ i < m + 1 by omega]

theorem w531630 (m : ℕ) (i : ℕ) :
    w398937 m (w868153 U) i = (if i < m then 1 else if i = m then 0 else 0 : ℝ≥0) • w868153 U := by
  unfold w398937
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem w939464 (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    w287704 U m ε i = (if i < m then 1 else if i = m then 1 - ε else 0 : ℝ≥0) • w868153 U := by
  unfold w287704
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem w651279 (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    w352953 U m ε i = (if i < m then 1 else if i = m then ε else 0 : ℝ≥0) • w868153 U := by
  unfold w352953
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem w076435 (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m n : ℕ} (hm : m < n) {f : ℕ → ℝ → ℝ≥0}
    (x₁ : ℝ≥0) (hx : x₁ ≤ 1) (hf : ∀ i, f i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • w868153 U) :
    w849085 n f := by
  refine w253841 hU hUI _ hf (fun i => ?_) (fun i => ?_) (fun i hi => ?_)
  · split_ifs <;> simp [hx]
  · rcases lt_trichotomy (i + 1) m with h | h | h
    · simp [h, show i < m by omega]
    · simp [h, show i < m by omega, hx]
    · simp [not_lt.2 h.le, h.ne']
  · simp [show ¬ i < m by omega, show i ≠ m by omega]

end w883580.Cone.w643795
