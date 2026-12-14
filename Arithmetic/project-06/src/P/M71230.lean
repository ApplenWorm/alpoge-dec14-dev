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
  rw [w800161, w800161, ← w023787 ρ e hy, mul_div_cancel₀ b hy.ne']

theorem w037974 (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    w560912.w663959 (v538031 h W (s • ξ)) (v538031 h W (t • η)) =
      (w560912.w663959 (v538031 h W ξ) (v538031 h W η)).map fun p => (s * p.1, t * p.2) :=
  w560912.w562734 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), w667889 h W ξ hs,
      w667889 h W η ht, ← w560912.w076839]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, div_le_iff₀' hs, div_le_iff₀' ht]

theorem w527013 (e : E) {y : ℝ} (hy : 0 < y) : (v538031 h W (y • e)).v008408 = (v538031 h W e).v008408.map (y * ·) :=
  w560912.w556583 _ fun b => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, w667889 h W e hy, ← w560912.w212221]
    congr 1
    ext x
    simp [div_le_iff₀' hy]

theorem w685057 (e : E) : (v538031 h W (-e)).v008408 = (v538031 h W e).v008408.map fun x => -x := by
  have tail_neg : ∀ c, ((v538031 h W e).v008408.map fun x => -x).real (Ici c) = (v538031 h W e).v008408.real (Iic (-c)) :=
    fun c => by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
      congr 1
      ext x
      simp
  have lower : ∀ b, (v538031 h W e).v008408.real (Iio b) = 1 - v440542 ρ e b := fun b => by
    rw [w560912.w600026, w629896 h, w800161, w237527]
  refine w165012 (fun c c' hc => ?_) fun c c' hc => ?_
  · have := w732947 h ρ e (neg_lt_neg hc)
    rw [neg_neg] at this
    rw [w416912, tail_neg]
    exact le_trans (by rw [lower]; linarith) (measureReal_mono Iio_subset_Iic_self)
  · have := w984374 h ρ e (-c)
    rw [neg_neg] at this
    rw [w416912, tail_neg]
    exact (measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))).trans (by rw [lower]; linarith)

theorem w678945 (e : E) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(v538031 h W e).v008408 = ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := by
  have pos : ∀ (e : E) {t : ℝ}, 0 < t → ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(v538031 h W e).v008408 =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := fun e t ht => by
    have := w186445 h W (t • e)
    rwa [w527013 h W e ht, lintegral_map (by fun_prop) (by fun_prop), norm_smul, Real.norm_of_nonneg ht.le]
      at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := pos (-e) (neg_pos.2 ht)
    rw [w685057, lintegral_map (by fun_prop) (by fun_prop)] at this
    simpa using this
  · simp
  · exact pos e ht

theorem w186465 (e : E) (t : ℝ) : Integrable (fun x => Real.exp (t * x)) (v538031 h W e).v008408 :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
    (by rw [w678945]; exact ENNReal.ofReal_ne_top)

theorem w827272 (e : E) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(v538031 h W e).v008408 = Real.exp ((t * ‖e‖) ^ 2 / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop),
    w678945, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem w165754 (e : E) : (v538031 h W e).v008408 = (gaussianReal 0 1).map (‖e‖ * ·) := by
  refine Measure.map_id.symm.trans (w863170 measurable_id (by fun_prop) (w186465 h W e)
    (funext fun t => ?_))
  simp only [mgf, id, ← mul_assoc]
  rw [w827272, w688907]

theorem w835159 (e : E) : (v538031 h W e).v463997 = 0 := by
  rw [w560912.v463997, w165754, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal,
    mul_zero]

theorem w653501 (ξ η : E) (a b : ℝ) : (v538031 h W ξ).step a ⊓ (v538031 h W η).step b =
    W.read Unit (ρ.v804236 ξ a ⟨0, 0⟩ ⊓ ρ.v804236 η b ⟨0, 0⟩) :=
  (w639203 W (w028741 ρ _ _ _) (w228764 ρ _ _ _) (w028741 ρ _ _ _) (w228764 ρ _ _ _)).symm

theorem w077604 (ξ η : E) :
    (v538031 h W (ξ + η)).v008408 = (w560912.w663959 (v538031 h W ξ) (v538031 h W η)).map fun p => p.1 + p.2 := by
  refine w560912.w942824 (fun a b => ?_) (by simp [w835159])
  rw [w653501, w800161]
  exact (W.read Unit).mono (h.w273772 ρ ξ η 0 a b)

theorem w591260 (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    w953428 (w560912.w663959 (v538031 h W ξ) (v538031 h W η)) s t = Real.exp (‖s • ξ + t • η‖ ^ 2 / 2) := by
  have := w827272 h W (s • ξ + t • η) 1
  rw [w077604, w037974 h W ξ η hs ht, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at this
  simpa only [one_mul, w953428] using this

theorem w312158 (ξ η : E) : w774012 (w560912.w663959 (v538031 h W ξ) (v538031 h W η)) := by
  refine w536217 (fun s => ?_) fun t => ?_
  · have := w186465 h W ξ s
    rw [← w560912.w687610 _ (v538031 h W η)] at this
    exact this.comp_measurable measurable_fst
  · have := w186465 h W η t
    rw [← w560912.w362420 (v538031 h W ξ)] at this
    exact this.comp_measurable measurable_snd

theorem w119598 (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) : w560912.w663959 (v538031 h W ξ) (v538031 h W η) = w010032 p q s := by
  refine w551483 (w312158 h W ξ η) (w709638 p q s) fun a ha b hb => ?_
  rw [w591260 h W ξ η ha hb, w921586, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, ← hp, ← hq, ← hs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  ring

end w357961.v174784.w114815
