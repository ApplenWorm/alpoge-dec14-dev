module

public import P.M78772
public import P.M78890

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w114815

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : w879198 E E}
  (h : w461013 r) {ρ : w256928 r} (W : w875043 ρ)
include h

theorem w667889 (e : E) {y : ℝ} (hy : 0 < y) (b : ℝ) :
    (v538031 h W (y • e)).step b = (v538031 h W e).step (b / y) := by
  rw [w800161, w800161, ← w023787 _ e hy (b / y), mul_div_cancel₀ b hy.ne']

theorem w037974 (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    w560912.w663959 (v538031 h W (s • ξ)) (v538031 h W (t • η)) =
      (w560912.w663959 (v538031 h W ξ) (v538031 h W η)).map fun p => (s * p.1, t * p.2) := by
  refine w560912.w562734 _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    w667889 h W ξ hs, w667889 h W η ht, ← w560912.w076839]
  congr 1
  ext p
  simp [Prod.le_def, div_le_iff₀' hs, div_le_iff₀' ht]

theorem w527013 (e : E) {y : ℝ} (hy : 0 < y) :
    (v538031 h W (y • e)).v008408 = (v538031 h W e).v008408.map (y * ·) := by
  refine w560912.w556583 _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, w667889 h W e hy,
    ← w560912.w212221]
  congr 1
  ext x
  simp [div_le_iff₀' hy]

theorem w685057 (e : E) : (v538031 h W (-e)).v008408 = (v538031 h W e).v008408.map fun x => -x := by
  have low : ∀ b, (v538031 h W e).v008408.real (Iio b) = 1 - v440542 ρ e b := fun b => by
    rw [w560912.w600026, w629896 h, w800161, w237527]
  have pre : ∀ c, (fun x : ℝ => -x) ⁻¹' Ici c = Iic (-c) := fun c => by
    ext x
    simp
  apply w165012 <;> intro c c' hc <;>
    rw [map_measureReal_apply measurable_neg measurableSet_Ici, pre, w416912]
  · calc v440542 ρ (-e) c' ≤ 1 - v440542 ρ e (-c) := by
          have := w732947 h ρ e (neg_lt_neg hc)
          rw [neg_neg] at this
          linarith
      _ = _ := (low _).symm
      _ ≤ _ := measureReal_mono Iio_subset_Iic_self
  · calc _ ≤ (v538031 h W e).v008408.real (Iio (-c)) :=
          measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))
      _ ≤ v440542 ρ (-e) c := by
          have := w984374 h ρ e (-c)
          rw [neg_neg] at this
          linarith [low (-c)]

theorem w678945 (e : E) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(v538031 h W e).v008408 =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := by
  have pos : ∀ e : E, ∀ t > (0 : ℝ), ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(v538031 h W e).v008408 =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := fun e t ht => by
    have := w186445 h W (t • e)
    rwa [w527013 h W e ht, lintegral_map (by fun_prop) (by fun_prop), norm_smul,
      Real.norm_of_nonneg ht.le] at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := pos (-e) (-t) (neg_pos.2 ht)
    rw [w685057, lintegral_map (by fun_prop) (by fun_prop), norm_neg, neg_mul,
      neg_sq] at this
    simpa using this
  · simp
  · exact pos e t ht

theorem w186465 (e : E) (t : ℝ) :
    Integrable (fun x => Real.exp (t * x)) (v538031 h W e).v008408 :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (.of_forall fun _ => (Real.exp_pos _).le)).1 (by simp [w678945])

theorem w827272 (e : E) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(v538031 h W e).v008408 = Real.exp ((t * ‖e‖) ^ 2 / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop), w678945, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem w165754 (e : E) : (v538031 h W e).v008408 = (gaussianReal 0 1).map (‖e‖ * ·) := by
  have := w863170 (μ := (v538031 h W e).v008408) (μ' := gaussianReal 0 1) (X := id)
    (Y := (‖e‖ * ·)) measurable_id (by fun_prop) (w186465 h W e) (by
      ext t
      simp only [mgf, id, ← mul_assoc, w827272, w688907])
  rwa [Measure.map_id] at this

theorem w835159 (e : E) : (v538031 h W e).v463997 = 0 := by
  rw [w560912.v463997, w165754, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem w653501 (ξ η : E) (a b : ℝ) : (v538031 h W ξ).step a ⊓ (v538031 h W η).step b =
    W.read Unit (ρ.v804236 ξ a ⟨0, 0⟩ ⊓ ρ.v804236 η b ⟨0, 0⟩) := by
  rw [w800161, w800161, w639203 W (w028741 _ _ _ _) (w228764 _ _ _ _)
    (w028741 _ _ _ _) (w228764 _ _ _ _)]

theorem w077604 (ξ η : E) :
    (v538031 h W (ξ + η)).v008408 = (w560912.w663959 (v538031 h W ξ) (v538031 h W η)).map fun p => p.1 + p.2 :=
  w560912.w942824 (fun a b => by
      rw [w653501, w800161]
      exact (W.read Unit).monotone (h.w273772 ρ ξ η 0 a b))
    (by simp [w835159])

theorem w591260 (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    w953428 (w560912.w663959 (v538031 h W ξ) (v538031 h W η)) s t = Real.exp (‖s • ξ + t • η‖ ^ 2 / 2) := by
  have := w827272 h W (s • ξ + t • η) 1
  rw [w077604, w037974 h W ξ η hs ht, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at this
  simpa [w953428] using this

theorem w312158 (ξ η : E) : w774012 (w560912.w663959 (v538031 h W ξ) (v538031 h W η)) := by
  refine w536217 (fun s => ?_) (fun t => ?_)
  · have := w186465 h W ξ s
    rwa [← w560912.w687610 _ (v538031 h W η), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this
  · have := w186465 h W η t
    rwa [← w560912.w362420 (v538031 h W ξ), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this

theorem w119598 (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) : w560912.w663959 (v538031 h W ξ) (v538031 h W η) = w010032 p q s := by
  refine w551483 (w312158 h W ξ η) (w709638 p q s) fun a ha b hb => ?_
  rw [w591260 h W ξ η ha hb, w921586, norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  linear_combination (-a ^ 2) * hp - 2 * a * b * hq - b ^ 2 * hs

end w357961.v174784.w114815
