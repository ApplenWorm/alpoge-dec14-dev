import Mathlib
set_option autoImplicit false

namespace w675311.w776185.w029086
open Filter Topology Asymptotics

theorem v784864 {A : Type} [Ring A] {p q w : A} (hp : p * p = p) (hq : q * q = q) (r : (p + q - 1) * w = 1) (l : w * (p + q - 1) = 1) :
    w * p * q = q ∧ q * (w * p) = w * p ∧ p * (w * p) = p ∧ w * p * p = w * p ∧ (1 - q) * -(w * (1 - q)) = 1 - q := by
  have a : (p + q - 1) * q = p * q := by rw [sub_mul, add_mul, hq, one_mul, add_sub_cancel_right]
  have b : p * (p + q - 1) = p * q := by rw [mul_sub, mul_add, hp, mul_one, add_sub_cancel_left]
  have a' : (p + q - 1) * p = q * p := by rw [sub_mul, add_mul, hp, one_mul, add_sub_cancel_left]
  have b' : q * (p + q - 1) = q * p := by rw [mul_sub, mul_add, hq, mul_one, add_sub_cancel_right]
  have c : w * p = q * w := by rw [← mul_one (w * p), ← r, ← mul_assoc, mul_assoc w, b, ← a, ← mul_assoc w, l, one_mul]
  have c' : w * q = p * w := by rw [← mul_one (w * q), ← r, ← mul_assoc, mul_assoc w, b', ← a', ← mul_assoc w, l, one_mul]
  refine ⟨by rw [mul_assoc, ← a, ← mul_assoc, l, one_mul], by rw [c, ← mul_assoc, hq], by rw [c, ← mul_assoc, ← b, mul_assoc, r, mul_one], by rw [mul_assoc, hp], ?_⟩
  have d : (1 - q) * (p - 1) = (1 - q) * (p + q - 1) := by
    rw [sub_mul 1 q (p + q - 1), b']
    noncomm_ring
  have e : -(w * (1 - q)) = (p - 1) * w := by
    rw [mul_sub, c']
    noncomm_ring
  rw [e, ← mul_assoc, d, mul_assoc, r, mul_one]
theorem w301269 {A : Type} [Ring A] {p q q' w w' x y : A} (r : (p + q - 1) * w = 1) (l : w' * (p + q' - 1) = 1) (g : q * (w * p) = w * p) :
    w' * p - w * p - -(w * (1 - q)) * (x * (w * p)) = -(w' * ((q' - q - ((1 - q) * x * q + q * y * (1 - q))) * (w * p))) - (w' - w) * ((1 - q) * (x * (w * p))) := by
  have a : w' * ((q' - q) * (w * p)) = w * p - w' * p := by
    rw [show q' - q = p + q' - 1 - (p + q - 1) by abel, sub_mul, mul_sub, ← mul_assoc w' (p + q' - 1), l, one_mul, ← mul_assoc (p + q - 1), r, one_mul]
  rw [sub_mul (q' - q), add_mul, mul_assoc _ q, mul_assoc _ (1 - q) (w * p), sub_mul 1 q (w * p), g, one_mul, sub_self, mul_zero, add_zero, mul_sub w', a]
  noncomm_ring

variable {B A : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] [NormedRing A] [NormedAlgebra ℂ A]
theorem v046139 (θ' : B →ₗ⋆[ℂ] A) : Continuous θ' :=
  LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) ⟨⟨θ', θ'.map_add⟩, fun r x => by
    show θ' (r • x) = r • θ' x
    rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]⟩

theorem v044035 [CompleteSpace A] (O : Set B) (P : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A) (o : IsOpen O) (id : ∀ t ∈ O, P t * P t = P t)
    (d : ∀ s ∈ O, (fun t => P t - P s - ((1 - P s) * θ s (t - s) * P s + P s * θ' s (t - s) * (1 - P s))) =o[𝓝 s] fun t => t - s) (s : B) (hs : s ∈ O) :
    ∃ G : B → A, G s = P s ∧ (∀ v, fderiv ℂ G s v = (1 - P s) * θ s v * P s) ∧
      ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ G t ∧ G t * P t = P t ∧ P t * G t = G t ∧ P s * G t = P s ∧ G t * P s = G t ∧ ∀ v, (1 - P t) * fderiv ℂ G t v = (1 - P t) * θ t v * G t := by
  have c (t : B) (m : t ∈ O) : ContinuousAt (fun t => P s + P t - 1) t := by
    have c₁ := (θ t).continuous_of_finiteDimensional
    have c₂ := v046139 (θ' t)
    have c₃ : Continuous fun x => P t + ((1 - P t) * θ t (x - t) * P t + P t * θ' t (x - t) * (1 - P t)) := by fun_prop
    have : Tendsto P (𝓝 t) (𝓝 (P t)) := by
      simpa [sub_sub] using ((d t m).trans_tendsto ((continuous_sub_right t).tendsto' t 0 (sub_self t))).add (c₃.tendsto t)
    exact (this.const_add _).sub_const 1
  let w : B → A := fun t => Ring.inverse (P s + P t - 1)
  have a (t : B) (m : t ∈ O) (u : IsUnit (P s + P t - 1)) := v784864 (id s hs) (id t m) (Ring.mul_inverse_cancel _ u) (Ring.inverse_mul_cancel _ u)
  have key (t : B) (m : t ∈ O) (u : IsUnit (P s + P t - 1)) : ∃ L : B →L[ℂ] A, HasFDerivAt (fun t => w t * P s) L t ∧ ∀ v, L v = -(w t * (1 - P t)) * (θ t v * (w t * P s)) := by
    let M : A → B →L[ℂ] A := fun z => LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ z ∘ₗ LinearMap.mulRight ℂ (w t * P s) ∘ₗ θ t)
    have w364621 : ContinuousAt w t := ContinuousAt.comp (f := fun t => P s + P t - 1) (NormedRing.inverse_continuousAt u.unit) (c t m)
    have o₁ : (fun x => w x * ((P x - P t - ((1 - P t) * θ t (x - t) * P t + P t * θ' t (x - t) * (1 - P t))) * (w t * P s))) =o[𝓝 t] fun x => ‖x - t‖ := by
      simpa only [one_mul, mul_one] using (w364621.isBigO_one ℝ).mul_isLittleO ((d t m).norm_right.mul_isBigO (isBigO_const_one ℝ (w t * P s) _))
    have o₂ : (fun x => (w x - w t) * M (1 - P t) (x - t)) =o[𝓝 t] fun x => ‖x - t‖ := by
      simpa only [one_mul] using ((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 w364621)).mul_isBigO ((M (1 - P t)).isBigO_sub _ t).norm_right
    refine ⟨M (-(w t * (1 - P t))), .of_isLittleO ((o₁.neg_left.sub o₂).of_norm_right.congr' ?_ EventuallyEq.rfl), fun _ => rfl⟩
    filter_upwards [(c t m).eventually (Units.isOpen.mem_nhds u)] with x w093729
    exact (w301269 (Ring.mul_inverse_cancel _ u) (Ring.inverse_mul_cancel _ w093729) (a t m u).2.1).symm
  have q : (P s + P s - 1) * (P s + P s - 1) = 1 := by
    rw [sub_mul, add_mul, mul_sub, mul_add, id s hs]
    noncomm_ring
  have u : IsUnit (P s + P s - 1) := ⟨⟨_, _, q, q⟩, rfl⟩
  have g : w s * P s = P s := (a s hs u).2.2.2.1.symm.trans (a s hs u).1
  refine ⟨fun t => w t * P s, g, fun v => ?_, ?_⟩
  · obtain ⟨L, h, e⟩ := key s hs u
    have : w s = P s + P s - 1 := left_inv_eq_right_inv (Ring.inverse_mul_cancel _ u) q
    rw [h.fderiv, e, mul_sub, g, mul_one, this, mul_assoc]
    congr 1
    abel
  · filter_upwards [(c s hs).eventually (Units.isOpen.mem_nhds u), o.mem_nhds hs] with t u m
    obtain ⟨L, h, e⟩ := key t m u
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := a t m u
    exact ⟨h.differentiableAt, a₁, a₂, a₃, a₄, fun v => by rw [h.fderiv, e, ← mul_assoc, a₅, mul_assoc]⟩
end w675311.w776185.w029086
