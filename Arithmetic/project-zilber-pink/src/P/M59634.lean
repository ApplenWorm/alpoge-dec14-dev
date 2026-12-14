module

public import P.M44995
import P.M01774

@[expose] public section

open scoped NNReal
noncomputable section
namespace w357961.w080701.w354910
variable {p : ℕ}

theorem w932480 (γ : w354910 (p := p)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (A.indicator γ.1) ∧ BddAbove (A.indicator γ.1 '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.indicator hA, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self A γ.1 μ).trans (hC ⟨μ, hμ, rfl⟩)

def on (γ : w354910 (p := p)) {A : Set ℝ} (hA : MeasurableSet A) : w354910 (p := p) := ⟨_, w932480 γ hA⟩
theorem w606683 : Measurable Real.toNNReal ∧ BddAbove (Real.toNNReal '' Set.Ico 1 (p : ℝ)) := by
  refine ⟨measurable_id.real_toNNReal, (p : ℝ).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le

protected def v011996 : w354910 (p := p) := ⟨_, w606683⟩
def v500975 (γ : w354910 (p := p)) (n : ℤ) : Set ℝ := {μ | γ.1 μ = μ * (p : ℝ) ^ n}
theorem w947373 (γ : w354910 (p := p)) (n : ℤ) : MeasurableSet (γ.v500975 n) :=
  measurableSet_eq_fun γ.2.1.coe_nnreal_real (measurable_id.mul_const _)

variable [Fact p.Prime] {t μ : ℝ}
theorem w459553 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

theorem w162161 (ht : 0 < t) (hμ : 0 < μ) : t ≤ w747087 p t μ ∧ w747087 p t μ < p * t := by
  rw [w747087, ite_eq_right ht.ne']
  exact w003241.v509008 w459553 ht hμ

theorem w229048 (ht : 0 ≤ t) (hμ : 0 < μ) : t ≤ w747087 p t μ ∧ w747087 p t μ ≤ p * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [w747087]
  · exact (w162161 ht hμ).imp_right le_of_lt

theorem w128930 (ht : 0 < t) (hμ : 0 < μ) {n : ℤ}
    (h : t ≤ μ * (p : ℝ) ^ n ∧ μ * (p : ℝ) ^ n < p * t) :
    w747087 p t μ = μ * (p : ℝ) ^ n := by
  rw [w747087, ite_eq_right ht.ne', w003241.v633342 w459553 hμ (w003241.v509008 w459553 ht hμ) h]

theorem w059247 (ht : 0 < t) (hμ : 0 < μ) : w747087 p (w747087 p t μ) μ = w747087 p t μ := by
  have hc := ht.trans_le (w162161 (p := p) ht hμ).1
  obtain ⟨N, e⟩ : ∃ N : ℤ, w747087 p t μ = μ * (p : ℝ) ^ N := ⟨_, ite_eq_right ht.ne'⟩
  rw [e] at hc ⊢
  exact w128930 hc hμ ⟨le_rfl, lt_mul_of_one_lt_left hc w459553⟩

theorem w204684 {t' : ℝ} (ht : 0 < t) (hμ : 0 < μ) (h : t < t') (h' : t' < p * t) :
    w747087 p t' μ = w747087 p t μ ∨ w747087 p t' μ = p * w747087 p t μ := by
  have hw := w162161 (p := p) ht hμ
  have hp : (0 : ℝ) < p := one_pos.trans (w459553 (p := p))
  obtain ⟨N, e⟩ : ∃ N : ℤ, w747087 p t μ = μ * (p : ℝ) ^ N := ⟨_, ite_eq_right ht.ne'⟩
  rw [e] at hw ⊢
  by_cases hc : t' ≤ μ * (p : ℝ) ^ N
  · exact .inl (w128930 (ht.trans h) hμ ⟨hc, by nlinarith⟩)
  have e' : μ * (p : ℝ) ^ (N + 1) = p * (μ * (p : ℝ) ^ N) := by rw [zpow_add_one₀ hp.ne']; ring
  exact .inr ((w128930 (ht.trans h) hμ (by rw [e']; constructor <;> nlinarith)).trans e')

variable (γ : w354910 (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
private theorem w483221 : (γ.1 μ : ℝ) ≤ w747087 p (γ.1 μ) μ ∧ w747087 p (γ.1 μ) μ ≤ p * γ.1 μ :=
  w229048 (γ.1 μ).coe_nonneg (one_pos.trans_le hμ.1)

theorem v515482 : (γ.v365686.1 μ : ℝ) = w747087 p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).coe_nonneg.trans (w483221 γ hμ).1)

theorem v539194 : γ.1 μ ≤ γ.v365686.1 μ :=
  NNReal.coe_le_coe.1 ((w483221 γ hμ).1.trans_eq (v515482 γ hμ).symm)

theorem v227764 : γ.v365686.1 μ ≤ p * γ.1 μ :=
  NNReal.coe_le_coe.1 <| by simpa [v515482 γ hμ] using (w483221 γ hμ).2

theorem w479151 : γ.v365686.1 μ = 0 ∨ ∃ n : ℤ, γ.v365686.1 μ = μ * (p : ℝ) ^ n := by
  have e := v515482 γ hμ
  unfold w747087 at e
  split_ifs at e
  exacts [.inl (by exact_mod_cast e), .inr ⟨_, e⟩]

theorem w989592 : (γ.w929785.1 μ : ℝ) = max (w747087 p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  change ((γ.v365686.1 μ - (p + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, v515482 γ hμ]
  congr 1; push_cast; ring

theorem w213255 : (γ.w359030.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - w747087 p (γ.1 μ) μ) 0 := by
  change (((p + 1) / 2 * γ.1 μ - γ.v365686.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, v515482 γ hμ]
  congr 1; push_cast; ring

theorem w977352 : (γ.w359030.1 μ - γ.w929785.1 μ : ℝ) = (p + 1) * γ.1 μ / 2 - w747087 p (γ.1 μ) μ := by
  rw [w213255 γ hμ, w989592 γ hμ, max_def, max_def]
  split_ifs <;> linarith

omit hμ in
theorem w177118 (μ : ℝ) : γ.w359030.1 μ * γ.w929785.1 μ = 0 := by
  rcases le_total ((p + 1) / 2 * γ.1 μ) (γ.v365686.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)

theorem w241825 :
    (γ.w929785.1 μ + γ.w359030.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - w747087 p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.w359030.1 μ * γ.w929785.1 μ : ℝ) = 0 := by exact_mod_cast w177118 γ μ
  rw [← w977352 γ hμ]
  linear_combination 4 * h

theorem v975481 : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.w929785.1 μ = 2 * γ.v365686.1 μ + 2 * γ.w359030.1 μ := by
  apply NNReal.coe_injective
  push_cast
  linarith [w977352 γ hμ, v515482 γ hμ]

omit hμ in
theorem w822731 (μ : ℝ) : 2 * γ.w929785.1 μ ≤ ((p : ℝ≥0) + 2) * γ.v365686.1 μ :=
  mul_le_mul' le_add_self tsub_le_self

theorem w087624 : 2 * γ.w359030.1 μ ≤ ((p : ℝ≥0) + 2) * γ.v365686.1 μ := by
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [w213255 γ hμ, v515482 γ hμ, max_def]
  have h := (γ.1 μ).coe_nonneg.trans (w483221 γ hμ).1
  split_ifs <;> nlinarith [(w483221 γ hμ).1, mul_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) h]

end w357961.w080701.w354910
