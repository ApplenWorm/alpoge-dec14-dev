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
theorem w477423 (μ : ℝ) : w747087 p 0 μ = 0 := by simp [w747087]
omit [Fact p.Prime] in
theorem w404608 (ht : 0 < t) (μ : ℝ) :
    w747087 p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := by simp [w747087, ht.ne']
theorem w362514 (ht : 0 < t) (hμ : 0 < μ) : t ≤ w747087 p t μ ∧ w747087 p t μ < p * t := by
  rw [w404608 ht]; exact w003241.v509008 w459553 ht hμ
theorem w128930 (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n)
    (h₂ : μ * (p : ℝ) ^ n < p * t) : w747087 p t μ = μ * (p : ℝ) ^ n := by
  rw [w404608 ht, w003241.v633342 w459553 hμ (w003241.v509008 w459553 ht hμ) ⟨h₁, h₂⟩]
theorem w924131 (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : w747087 p t μ = μ := by
  simpa using w128930 (n := 0) ht (ht.trans_le h₁) (by simpa) (by simpa)
theorem w060304 (hμ : 0 < μ) (ht : 0 ≤ t) : w747087 p t (p * μ) = w747087 p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [w747087]
  have hp : (0 : ℝ) < p := one_pos.trans w459553
  have h := w362514 ht (mul_pos hp hμ) (p := p)
  rw [w404608 ht, mul_assoc, mul_left_comm, ← zpow_one_add₀ hp.ne'] at h ⊢
  exact (w128930 ht hμ h.1 h.2).symm
theorem w807710 (ht : 0 < t) (hμ : 0 < μ) (h : w747087 p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, w747087 p s μ = w747087 p t μ := by
  have hp : (0 : ℝ) < p := one_pos.trans w459553
  obtain ⟨h₁, h₂⟩ := w362514 ht hμ (p := p)
  filter_upwards [Ioo_mem_nhds ((div_lt_iff₀ hp).2 (by linarith)) (h₁.lt_of_ne' h)] with s hs
  have h₀ := (div_pos (ht.trans_le h₁) hp).trans hs.1
  have := (div_lt_iff₀ hp).1 hs.1
  rw [w404608 ht] at hs this ⊢
  exact w128930 h₀ hμ hs.2.le (by linarith)
omit [Fact p.Prime] in
theorem w289555 {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun μ => w747087 p (f μ) μ :=
  Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul
    ((measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp
      ((hf.div measurable_id).log.div_const _).ceil))
def w057002 (p : ℕ) (t μ : ℝ) : ℝ := |(p + 1) * t / 2 - w747087 p t μ|
omit [Fact p.Prime] in
theorem w641667 : 0 ≤ w057002 p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem w935060 : w057002 p t μ ^ 2 = ((p + 1) * t / 2 - w747087 p t μ) ^ 2 := sq_abs _
theorem w329281 (ht : 0 ≤ t) (hμ : 0 < μ) : w057002 p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [w057002, w747087]
  obtain ⟨h₁, h₂⟩ := w362514 ht hμ (p := p)
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem w774931 (ht : 0 ≤ t) (hμ : 0 < μ) : w057002 p t μ ≤ (p + 1) / 2 * t :=
  (w329281 ht hμ).trans (by linarith)
theorem w476013 (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) :
    w057002 p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [w057002, w747087]; positivity
  have hp := w459553 (p := p)
  obtain ⟨h₁, h₂⟩ := w362514 ht hμ (p := p)
  have hx : 0 ≤ μ * (p : ℝ) ^ n := by positivity
  rcases lt_trichotomy n ⌈Real.logb p (t / μ)⌉ with h | rfl | h
  · have h₃ := w003241.w622588 hp hμ h
    rw [← w404608 ht] at h₃
    have := lt_of_mul_lt_mul_left (h₃.trans_lt h₂) (by linarith)
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (le_abs_self _)
  · rw [w057002, w404608 ht]
  · have h₃ := w003241.w622588 hp hμ h
    rw [← w404608 ht] at h₃
    have := mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ p)
    have := le_mul_of_one_le_left (ht.le.trans h₁) hp.le
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (neg_le_abs _)
theorem w504017 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    w057002 p t μ ≤ w057002 p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa [abs_of_nonneg ht, w057002, w747087] using w774931 ht hμ
  have h := abs_sub_abs_le_abs_sub ((p + 1) * t / 2 - w747087 p s μ) ((p + 1) * s / 2 - w747087 p s μ)
  rw [show (p + 1) * t / 2 - w747087 p s μ - ((p + 1) * s / 2 - w747087 p s μ)
    = (p + 1) / 2 * (t - s) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (p + 1) / 2)] at h
  have := w476013 ht hμ ⌈Real.logb p (s / μ)⌉ (p := p)
  rw [← w404608 hs] at this
  unfold w057002 at *
  linarith
theorem w083303 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |w057002 p t μ - w057002 p s μ| ≤ (p + 1) / 2 * |t - s| :=
  abs_sub_le_iff.2 ⟨by linarith [w504017 hs ht hμ (p := p)],
    by rw [abs_sub_comm t s]; linarith [w504017 ht hs hμ (p := p)]⟩
theorem w512958 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |w057002 p t μ ^ 2 - w057002 p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h := add_le_add (w774931 ht hμ (p := p)) (w774931 hs hμ (p := p))
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg w641667 w641667)]
  calc _ ≤ ((p + 1) / 2 * t + (p + 1) / 2 * s) * ((p + 1) / 2 * |t - s|) :=
        mul_le_mul h (w083303 hs ht hμ) (abs_nonneg _)
          ((add_nonneg w641667 w641667).trans h)
    _ = _ := by ring
omit [Fact p.Prime] in
theorem w105977 (hμ : 0 < μ) : w057002 p t μ = μ * w057002 p (t / μ) 1 := by
  have : (p + 1) * t / 2 - w747087 p t μ = μ * ((p + 1) * (t / μ) / 2 - w747087 p (t / μ) 1) := by
    simp only [w747087, div_one, div_eq_zero_iff, hμ.ne', or_false]
    split_ifs with h0
    · simp [h0]
    · field_simp
  rw [w057002, w057002, this, abs_mul, abs_of_pos hμ]
theorem w290933 (ht : 0 ≤ t) : ContinuousOn (w057002 p t) (Ioi 0) := by
  have hL : LipschitzOnWith (Real.toNNReal ((p + 1) / 2)) (w057002 p · 1) (Ici 0) :=
    .of_dist_le_mul fun u hu v w573381 => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact w083303 w573381 hu one_pos
  exact (continuousOn_id.mul (hL.continuousOn.comp (continuousOn_const.div continuousOn_id
    fun _ hx => hx.ne') fun _ hx => div_nonneg ht hx.le)).congr fun μ hμ => w105977 hμ
section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem w192710 (γ : w354910 (p := p)) : γ.w617790 m = ∫ μ, 2 * w057002 p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [w354910.w617790, w935060]
include h
omit [Fact p.Prime] in
theorem w110748 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) : Integrable f m :=
  .of_bound hf.aestronglyMeasurable C (by filter_upwards [mem_ae_iff.2 h] with μ hμ using hC μ hμ)
theorem w729498 (γ : w354910 (p := p)) :
    Integrable (fun μ => 2 * w057002 p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨B, hB⟩ := γ.2.2
  have hγ := γ.2.1.coe_nnreal_real
  refine w110748 h (((continuous_abs.measurable.comp (((hγ.const_mul _).div_const _).sub
    (w289555 hγ))).pow_const 2).const_mul 2) (2 * ((p + 1) / 2 * B) ^ 2) fun μ hμ => ?_
  have := (w774931 (p := p) (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hB ⟨μ, hμ, rfl⟩)) (by positivity))
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exacts [w641667, this]
end Integral
end w357961.w080701.w499768
