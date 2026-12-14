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
  refine ⟨measurable_real_toNNReal, p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_iff_le_coe.2 hμ.2.le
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
  · exact ⟨(w162161 ht hμ).1, (w162161 ht hμ).2.le⟩
theorem w128930 (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h : t ≤ μ * (p : ℝ) ^ n ∧ μ * (p : ℝ) ^ n < p * t) :
    w747087 p t μ = μ * (p : ℝ) ^ n := by
  rw [w747087, ite_eq_right ht.ne', w003241.v633342 w459553 hμ (w003241.v509008 w459553 ht hμ) h]
theorem w059247 (ht : 0 < t) (hμ : 0 < μ) : w747087 p (w747087 p t μ) μ = w747087 p t μ := by
  have h := ht.trans_le (w162161 (p := p) ht hμ).1
  rw [w747087, ite_eq_right ht.ne'] at h
  nth_rw 2 3 [w747087]
  rw [ite_eq_right ht.ne']
  exact w128930 h hμ ⟨le_rfl, lt_mul_of_one_lt_left h w459553⟩
theorem w204684 {t' : ℝ} (ht : 0 < t) (hμ : 0 < μ) (h : t < t') (h' : t' < p * t) :
    w747087 p t' μ = w747087 p t μ ∨ w747087 p t' μ = p * w747087 p t μ := by
  have hp := w459553 (p := p)
  obtain ⟨h₁, h₂⟩ := w162161 (p := p) ht hμ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, w747087 p t μ = μ * (p : ℝ) ^ n := ⟨_, ite_eq_right ht.ne'⟩
  rw [hn] at h₁ h₂ ⊢
  rcases le_or_gt t' (μ * (p : ℝ) ^ n) with h₃ | h₃
  · exact .inl (w128930 (ht.trans h) hμ ⟨h₃, by nlinarith⟩)
  · have e : p * (μ * (p : ℝ) ^ n) = μ * (p : ℝ) ^ (n + 1) := by rw [zpow_add_one₀ (by linarith)]; ring
    exact .inr ((w128930 (ht.trans h) hμ (by rw [← e]; constructor <;> nlinarith)).trans e.symm)

variable (γ : w354910 (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
theorem v515482 : (γ.v365686.1 μ : ℝ) = w747087 p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).2.trans (w229048 (γ.1 μ).2 (one_pos.trans_le hμ.1)).1)
theorem v539194 : γ.1 μ ≤ γ.v365686.1 μ := by
  rw [← NNReal.coe_le_coe, γ.v515482 hμ]
  exact (w229048 (γ.1 μ).2 (one_pos.trans_le hμ.1)).1
theorem v227764 : γ.v365686.1 μ ≤ p * γ.1 μ := by
  rw [← NNReal.coe_le_coe, γ.v515482 hμ]
  exact (w229048 (γ.1 μ).2 (one_pos.trans_le hμ.1)).2
theorem w479151 : γ.v365686.1 μ = 0 ∨ ∃ n : ℤ, γ.v365686.1 μ = μ * (p : ℝ) ^ n := by
  rw [← NNReal.coe_eq_zero, γ.v515482 hμ, w747087]
  split_ifs
  exacts [.inl rfl, .inr ⟨_, rfl⟩]
theorem w989592 : (γ.w929785.1 μ : ℝ) = max (w747087 p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  rw [← γ.v515482 hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (_ - ((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ)) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem w213255 : (γ.w359030.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - w747087 p (γ.1 μ) μ) 0 := by
  rw [← γ.v515482 hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) - _) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem w977352 : (γ.w359030.1 μ - γ.w929785.1 μ : ℝ) = (p + 1) * γ.1 μ / 2 - w747087 p (γ.1 μ) μ := by
  rw [γ.w213255 hμ, γ.w989592 hμ, ← neg_sub ((p + 1) * (γ.1 μ : ℝ) / 2), max_zero_sub_max_neg_zero_eq_self]
omit hμ in
theorem w177118 (μ : ℝ) : γ.w359030.1 μ * γ.w929785.1 μ = 0 := by
  rcases le_total ((γ.smul ((p + 1) / 2)).1 μ) (γ.v365686.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)
theorem w241825 : (γ.w929785.1 μ + γ.w359030.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - w747087 p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.w359030.1 μ * γ.w929785.1 μ : ℝ) = 0 := by exact_mod_cast γ.w177118 μ
  rw [← γ.w977352 hμ]
  linarith
theorem v975481 : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.w929785.1 μ = 2 * γ.v365686.1 μ + 2 * γ.w359030.1 μ := by
  have h := γ.w977352 hμ
  rw [← γ.v515482 hμ] at h
  apply NNReal.coe_injective
  push_cast
  linarith
omit hμ in
theorem w822731 (μ : ℝ) : 2 * γ.w929785.1 μ ≤ ((p : ℝ≥0) + 2) * γ.v365686.1 μ :=
  mul_le_mul' le_add_self tsub_le_self
theorem w087624 : 2 * γ.w359030.1 μ ≤ ((p : ℝ≥0) + 2) * γ.v365686.1 μ :=
  calc 2 * γ.w359030.1 μ ≤ 2 * (((p : ℝ≥0) + 1) / 2 * γ.1 μ) := mul_le_mul' le_rfl tsub_le_self
    _ = ((p : ℝ≥0) + 1) * γ.1 μ := by field_simp
    _ ≤ _ := mul_le_mul' (by gcongr; exact one_le_two) (γ.v539194 hμ)

end w357961.w080701.w354910
