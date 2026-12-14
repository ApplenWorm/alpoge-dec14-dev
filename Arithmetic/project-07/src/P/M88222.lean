module

public import P.M44995
public import P.M01774

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace w357961.w080701.w499768
open w354910
variable {p : ℕ} [Fact p.Prime] {s t μ : ℝ}

theorem w459553 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
omit [Fact p.Prime] in
theorem w477423 (μ : ℝ) : w747087 p 0 μ = 0 := ite_eq_left rfl
omit [Fact p.Prime] in
theorem w404608 (ht : 0 < t) (μ : ℝ) : w747087 p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := ite_eq_right ht.ne'
theorem w362514 (ht : 0 < t) (hμ : 0 < μ) : t ≤ w747087 p t μ ∧ w747087 p t μ < p * t :=
  w404608 (p := p) ht μ ▸ w003241.v509008 w459553 ht hμ
theorem w128930 (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n) (h₂ : μ * (p : ℝ) ^ n < p * t) :
    w747087 p t μ = μ * (p : ℝ) ^ n := by
  rw [w404608 ht, w003241.v633342 w459553 hμ (w003241.v509008 w459553 ht hμ) ⟨h₁, h₂⟩]
theorem w924131 (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : w747087 p t μ = μ := by
  simpa using w128930 (p := p) ht (ht.trans_le h₁) (n := 0) (by simpa) (by simpa)
theorem w060304 (hμ : 0 < μ) (ht : 0 ≤ t) : w747087 p t (p * μ) = w747087 p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [w477423, w477423]
  have hp : (0 : ℝ) < p := one_pos.trans w459553
  have e : ∀ n : ℤ, p * μ * (p : ℝ) ^ (n - 1) = μ * (p : ℝ) ^ n := fun n => by
    rw [zpow_sub_one₀ hp.ne']; field_simp
  have h := w003241.v509008 (w459553 (p := p)) ht hμ
  rw [w404608 ht μ, ← e]
  exact w128930 ht (mul_pos hp hμ) (e _ ▸ h.1) (e _ ▸ h.2)
theorem w807710 (ht : 0 < t) (hμ : 0 < μ) (h : w747087 p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, w747087 p s μ = w747087 p t μ := by
  have hw := w362514 (p := p) ht hμ
  have h₂ : ∀ᶠ s in 𝓝 t, w747087 p t μ < p * s :=
    (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hw.2)
  filter_upwards [lt_mem_nhds ht, gt_mem_nhds (lt_of_le_of_ne hw.1 h.symm), h₂] with s hs h₁ h₂
  rw [w404608 ht] at h₁ h₂ ⊢
  exact w128930 hs hμ h₁.le h₂
omit [Fact p.Prime] in
theorem w289555 {f : ℝ → ℝ} (hf : Measurable f) : Measurable fun μ => w747087 p (f μ) μ := by
  refine Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
  exact (measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp (((hf.div measurable_id).log.div_const _).ceil)

def w057002 (p : ℕ) (t μ : ℝ) : ℝ := |(p + 1) * t / 2 - w747087 p t μ|
omit [Fact p.Prime] in
theorem w641667 : 0 ≤ w057002 p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem w935060 : w057002 p t μ ^ 2 = ((p + 1) * t / 2 - w747087 p t μ) ^ 2 := sq_abs _
theorem w329281 (ht : 0 ≤ t) (hμ : 0 < μ) : w057002 p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [w057002, w477423]
  have hw := w362514 (p := p) ht hμ
  exact abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩
theorem w774931 (ht : 0 ≤ t) (hμ : 0 < μ) : w057002 p t μ ≤ (p + 1) / 2 * t :=
  (w329281 ht hμ).trans (by linarith)
theorem w476013 (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) : w057002 p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht'
  · exact ((w774931 le_rfl hμ).trans_eq (mul_zero _)).trans (abs_nonneg _)
  have h := w329281 (p := p) ht hμ
  rcases lt_or_ge (μ * (p : ℝ) ^ n) t with h₁ | h₁
  · exact h.trans (le_abs.2 (.inl (by linarith)))
  rcases lt_or_ge (μ * (p : ℝ) ^ n) (p * t) with h₂ | h₂
  · rw [w057002, w128930 ht' hμ h₁ h₂]
  · exact h.trans (le_abs.2 (.inr (by linarith)))
theorem w504017 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    w057002 p t μ ≤ w057002 p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [sub_zero, abs_of_nonneg ht]
    linarith [w774931 (p := p) ht hμ, w641667 (p := p) (t := 0) (μ := μ)]
  refine (w476013 ht hμ ⌈Real.logb p (s / μ)⌉).trans ?_
  rw [← w404608 hs, w057002, ← abs_of_pos (show (0 : ℝ) < (p + 1) / 2 by positivity), ← abs_mul]
  refine le_of_eq_of_le ?_ (abs_add_le _ _)
  congr 1
  ring
theorem w083303 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |w057002 p t μ - w057002 p s μ| ≤ (p + 1) / 2 * |t - s| := by
  have h₁ := w504017 (p := p) hs ht hμ
  have h₂ := w504017 (p := p) ht hs hμ
  rw [abs_sub_comm s t] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem w512958 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |w057002 p t μ ^ 2 - w057002 p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h : w057002 p t μ + w057002 p s μ ≤ (p + 1) / 2 * (t + s) := by
    linarith [w774931 (p := p) ht hμ, w774931 (p := p) hs hμ]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg w641667 w641667)]
  refine (mul_le_mul h (w083303 hs ht hμ) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring
omit [Fact p.Prime] in
theorem w105977 (hμ : 0 < μ) : w057002 p t μ = μ * w057002 p (t / μ) 1 := by
  have h : w747087 p t μ = μ * w747087 p (t / μ) 1 := by
    simp only [w747087, div_eq_zero_iff, hμ.ne', or_false, div_one, one_mul]
    split_ifs <;> simp
  rw [w057002, w057002, h, ← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ]
  congr 1
  field_simp
theorem w290933 (ht : 0 ≤ t) : ContinuousOn (w057002 p t) (Ioi 0) := by
  have h : ContinuousOn (fun s => w057002 p s 1) (Ici 0) :=
    (LipschitzOnWith.of_dist_le_mul (K := (p + 1) / 2) fun x hx y hy => by
      simpa [Real.dist_eq] using w083303 (p := p) hy hx one_pos).continuousOn
  refine ContinuousOn.congr (continuousOn_id.mul (h.comp (f := fun μ => t / μ) ?_ ?_)) fun μ hμ => w105977 hμ
  · exact continuousOn_const.div continuousOn_id fun μ hμ => ne_of_gt hμ
  · exact fun μ hμ => div_nonneg ht (le_of_lt hμ)

section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem w192710 (γ : w354910 (p := p)) : γ.w617790 m = ∫ μ, 2 * w057002 p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [w617790, w935060]
include h
omit [Fact p.Prime] in
theorem w110748 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) :
    Integrable f m :=
  .of_bound hf.aestronglyMeasurable C ((show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono hC)
theorem w729498 (γ : w354910 (p := p)) : Integrable (fun μ => 2 * w057002 p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
  refine (w110748 h ?_ (((p + 1) / 2 * C) ^ 2) fun μ hμ => ?_).const_mul 2
  · exact (((hγ.const_mul _).div_const 2).sub (w289555 hγ)).abs.pow_const 2
  · have hle : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ w641667 ((w774931 (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans ?_) 2
    exact mul_le_mul_of_nonneg_left hle (by positivity)
end Integral

end w357961.w080701.w499768
