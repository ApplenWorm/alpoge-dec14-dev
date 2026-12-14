import P.M65533
import P.M15518
import P.M13423
import P.M08397
import P.M38144
set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w347935
open Matrix Filter Topology w581521.L NormedSpace
variable {n : ℕ} {L : w148367 n} {x y Y Y' : Fin n → ℝ} {Q T : w427199 n ℝ} {s t : ℝ}
theorem w749342 (h : Q.PosDef) (h' : (Q * T).PosSemidef) : 0 ≤ T.trace := by
  obtain ⟨c⟩ := w240553 h (T := T) (by
    have : (Q * T)ᵀ = Q * T := h'.1
    rwa [transpose_mul, show Qᵀ = Q from h.1] at this)
  refine (c.tr id fun a m => ?_).trans_eq (congrArg trace c.id)
  obtain ⟨v, z, e⟩ := c.w648953 a m
  have := h'.dotProduct_mulVec_nonneg v
  rw [← mulVec_mulVec, e, mulVec_smul, dotProduct_smul] at this
  exact (mul_nonneg_iff_of_pos_right (h.dotProduct_mulVec_pos z)).1 this
theorem w838497 (c : w609625 Q T) {u v : ℝ → ℝ} (h : ∀ a b, 0 ≤ (u a - u b) * (v a - v b)) :
    (c.F u).trace * (c.F v).trace ≤ n * (c.F (u * v)).trace := by
  have k : ∀ p q r s : ℝ, (∀ a, 0 ≤ p * (u a * v a) - q * u a - r * v a + s * 1) →
      0 ≤ p * (c.F (u * v)).trace - q * (c.F u).trace - r * (c.F v).trace + s * n := fun p q r s h => by
    simpa only [map_add, map_sub, map_smul, map_one, trace_add, trace_sub, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul] using c.tr (p • (u * v) - q • u - r • v + s • 1) fun a _ => h a
  linarith [k n (c.F v).trace (c.F u).trace (c.F (u * v)).trace fun a => by
    linarith [k 1 (v a) (u a) (u a * v a) fun b => by linarith [h a b]]]
theorem w924942 {X : Type} [TopologicalSpace X] {M : X → w427199 n ℝ} (c : Continuous M) {a : X} (h : (M a).PosDef) :
    ∀ᶠ b in 𝓝 a, (M b).IsHermitian → (M b).PosDef := by
  refine ((isCompact_sphere (0 : w295602 n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ M x *ᵥ v) fun v s => (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (h.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere s one_ne_zero))).mono fun x a p =>
        .of_dotProduct_mulVec_pos p fun v d => ?_
  have := a _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
  have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
  exact (mul_pos_iff_of_pos_left k).1 ((mul_pos_iff_of_pos_left k).1 this)
theorem w618078 (h : y ∈ w715738 L) (v : w295602 n ℝ) : exp (ad L ℝ (Real.pi • y)) *ᵥ v = w178655 L y *ᵥ v := by
  have h1 := congrArg (· *ᵥ v) h.1
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec] at h1
  rw [w758509, w178655, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
  generalize ad L ℝ y = A at h1
  refine dotProduct_eq _ _ fun u => ?_
  have d := fun t => ((w964983.G.w634777 A u v t).fun_add (((Real.hasDerivAt_sin t).fun_mul
    (w964983.G.w634777 A u (A *ᵥ v) t)).fun_add (((Real.hasDerivAt_cos t).const_add 1).fun_mul
      (w964983.G.w634777 A u (A *ᵥ A *ᵥ v) t)))).congr_deriv (g' := 0) (by rw [h1, mulVec_neg, dotProduct_neg]; ring)
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) Real.pi 0
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  rw [dotProduct_comm _ u, dotProduct_comm _ u, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith
variable (L) in
def w669397 (x y : w295602 n ℝ) : ℝ := (w178655 L x * w178655 L y).trace
variable (L) in
def v494659 (y Y : w295602 n ℝ) : w295602 n ℝ := exp (ad L ℝ Y) *ᵥ y
def w221971 (t a : ℝ) : ℝ := Real.exp (-2 * t * a)
theorem w232222 (s t : ℝ) : w221971 s * w221971 t = w221971 (s + t) := funext fun a => (Real.exp_add _ _).symm.trans (by
  unfold w221971
  ring_nf)
theorem w016844 : v494659 L y 0 = y := by rw [v494659, w611040, NormedSpace.exp_zero, one_mulVec]
theorem w044399 : w669397 L x y = w669397 L y x := trace_mul_comm _ _
theorem w676732 (p : w728383 L y Y) (t : ℝ) : w728383 L y (t • Y) := by rw [w728383, mulVec_smul, p, smul_neg]
theorem v385319 (h : x ∈ w715738 L) : w814766 L x * (w178655 L x * w178655 L y) = w814766 L y := by
  rw [w814766, w814766, neg_mul, mul_assoc, ← mul_assoc (w178655 L x), w310680 h.1, one_mul]
variable (h : y ∈ w715738 L) (p : w728383 L y Y)
include h
theorem w913341 : w669397 L y y = n := by rw [w669397, w310680 h.1, trace_one, Fintype.card_fin]
include p
theorem w281695 (c : w609625 (w814766 L y) (ad L ℝ Y)) (t : ℝ) : w178655 L (v494659 L y (t • Y)) = w178655 L y * c.F (w221971 t) := by
  have := (w676732 p t).v728589 h rfl
  rw [show -ad L ℝ (t • Y) = c.F ((-t) • id) by rw [map_smul, c.id, w758509, neg_smul], c.exp, ← map_mul] at this
  rw [← one_mul (w178655 L _), ← w310680 h.1, mul_assoc, v494659, this]
  exact congrArg (fun f => w178655 L y * c.F f) (funext fun a => (Real.exp_add _ _).symm.trans (congrArg Real.exp (by
    simp only [Pi.smul_apply, id, smul_eq_mul]
    ring)))
theorem w010760 (c : w609625 (w814766 L y) (ad L ℝ Y)) (s t : ℝ) : w669397 L (v494659 L y (s • Y)) (v494659 L y (t • Y)) = (c.F (w221971 (t - s))).trace := by
  rw [w669397, w281695 h p c t, show w221971 t = w221971 s * w221971 (t - s) by rw [w232222, add_sub_cancel], map_mul, ← mul_assoc (w178655 L y),
    ← w281695 h p, ← mul_assoc, show w178655 L (v494659 L y (s • Y)) * _ = 1 from w310680 ((w676732 p s).w877376 h).1, one_mul]
theorem conv (hx : x ∈ w715738 L) {r : ℝ} (a : w669397 L x y < r) (b : w669397 L x (v494659 L y Y) < r) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    w669397 L x (v494659 L y (t • Y)) < r := by
  obtain ⟨c⟩ := w240553 (w396750 h) (p.sym h)
  have h1 : ∀ f : ℝ → ℝ, (∀ a, 0 ≤ f a) → 0 ≤ (w178655 L x * w178655 L y * c.F f).trace := fun f hf => w749342 (w396750 hx) (by
    convert (w396750 h).posSemidef.conjTranspose_mul_mul_same (c.F (Real.sqrt ∘ f)) using 1
    rw [conjTranspose_eq_transpose_of_trivial, c.sym, mul_assoc (w814766 L y), ← map_mul, ← mul_assoc, v385319 hx]
    exact congrArg (fun f => w814766 L y * c.F f) (funext fun a => (Real.mul_self_sqrt (hf a)).symm))
  have h2 := h1 ((1 - t) • 1 + t • w221971 1 - w221971 t) fun a => by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-2 * 1 * a)) (sub_nonneg.2 t1) t0 (sub_add_cancel _ _)
    rw [Real.exp_zero, show (1 - t) • (0 : ℝ) + t • (-2 * 1 * a) = -2 * t * a by simp only [smul_eq_mul]; ring] at this
    exact sub_nonneg.2 this
  simp only [map_add, map_sub, map_smul, map_one, mul_add, mul_sub, mul_smul_comm, mul_one, mul_assoc, ← w281695 h p c,
    trace_add, trace_sub, trace_smul, one_smul] at h2
  exact (sub_nonneg.1 h2).trans_lt (convex_Iio r a b (sub_nonneg.2 t1) t0 (sub_add_cancel _ _))
theorem w350253 (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    w669397 L y (v494659 L y (s • Y)) * w669397 L (v494659 L y (s • Y)) (v494659 L y Y) ≤ n * w669397 L y (v494659 L y Y) := by
  obtain ⟨c⟩ := w240553 (w396750 h) (p.sym h)
  have k : ∀ t, 0 ≤ t → Antitone (w221971 t) := fun t t0 a b l =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left l (by linarith))
  have := w838497 c (u := w221971 (s - 0)) (v := w221971 (1 - s)) fun a b => (le_total a b).elim
    (fun l => mul_nonneg (sub_nonneg.2 (k _ (by linarith) l)) (sub_nonneg.2 (k _ (by linarith) l)))
    fun l => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (k _ (by linarith) l)) (sub_nonpos.2 (k _ (by linarith) l))
  rwa [w232222, show s - 0 + (1 - s) = 1 - 0 by ring, ← w010760 h p, ← w010760 h p, ← w010760 h p, zero_smul, one_smul, w016844] at this
theorem low : n + Y ⬝ᵥ w814766 L y *ᵥ Y ≤ w669397 L y (v494659 L y Y) := by
  obtain ⟨c⟩ := w240553 (w396750 h) (p.sym h)
  have k : ∀ x : ℝ, 0 ≤ x → 2 + x ^ 2 / 2 ≤ Real.exp x + Real.exp (-x) := fun x x0 => by
    linarith [Real.quadratic_le_exp_of_nonneg x0, Real.add_one_le_exp (-x)]
  have := c.tr (w221971 (1 - 0) + w221971 (0 - 1) - (2 : ℝ) • 1 - (2 : ℝ) • (id * id)) fun a _ => by
    show 0 ≤ Real.exp _ + Real.exp _ - 2 * 1 - 2 * (a * a)
    rw [show -2 * (1 - 0) * a = -(2 * a) by ring, show -2 * (0 - 1) * a = 2 * a by ring]
    rcases le_total 0 a with l | l
    · linarith [k (2 * a) (by linarith)]
    · have := k (-(2 * a)) (by linarith)
      rw [neg_neg] at this
      linarith
  simp only [map_add, map_sub, map_smul, map_one, map_mul, c.id, trace_add, trace_sub, trace_smul, trace_one,
    Fintype.card_fin, smul_eq_mul, ← w010760 h p c, zero_smul, one_smul, w016844, ← w891079] at this
  rw [w044399 (y := y)] at this
  rw [w814766, neg_mulVec, ← mulVec_mulVec, p, mulVec_neg, neg_neg]
  linarith
theorem inj (p' : w728383 L y Y') (e : v494659 L y Y = v494659 L y Y') : Y = Y' := by
  obtain ⟨d⟩ := w240553 (w396750 h) (T := w178655 L y * w178655 L (v494659 L y Y)) (by
    rw [← show (w814766 L y)ᵀ = w814766 L y from (w396750 h).1, ← transpose_mul, v385319 h, show (w814766 L y)ᵀ = w814766 L y from (w396750 h).1, v385319 h]
    exact (w396750 (p.w877376 h)).1)
  have k : ∀ Z, w728383 L y Z → v494659 L y Y = v494659 L y Z → d.F Real.log = ad L ℝ ((-2 : ℝ) • Z) := fun Z q e => by
    obtain ⟨c⟩ := w240553 (w396750 h) (q.sym h)
    have := w281695 h q c 1
    rw [one_smul] at this
    refine c.ext' fun a _ v w573381 => ?_
    rw [d.v987712 (a := w221971 1 a) (by rw [e, this, ← mul_assoc, w310680 h.1, one_mul, c.v987712 w573381]), w221971, Real.log_exp, w758509,
      smul_mulVec, w573381, smul_smul, mul_one]
  exact smul_right_injective _ (by norm_num) (w304938 h ((k Y p rfl).symm.trans (k Y' p' e)))
end w581521.w240050.w347935
