import P.M80590
import P.M62028

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace w581521.N.w490972
open Matrix Filter Topology w581521.w063846 NormedSpace w581521.L
open Complex hiding exp

theorem v233583 {𝔸 E F : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ₗ[ℝ] 𝔸) (c : 𝔸 →ₗ[ℝ] F) :
    HasStrictFDerivAt (fun z => c (exp (a z))) (c ∘ₗ a).toContinuousLinearMap 0 := by
  have h : HasStrictFDerivAt exp (1 : 𝔸 →L[ℝ] 𝔸) (a.toContinuousLinearMap 0) := by
    rw [map_zero]; exact hasStrictFDerivAt_exp_zero
  exact c.toContinuousLinearMap.hasStrictFDerivAt.comp 0 (h.comp 0 a.toContinuousLinearMap.hasStrictFDerivAt)
def v516306 (n : ℕ) : w427199 n ℝ →ₗ[ℝ] w523590 n where
  toFun A := A.map ofReal
  map_add' _ _ := funext₂ fun _ _ => ofReal_add _ _
  map_smul' _ _ := funext₂ fun _ _ => ofReal_mul _ _
section
open scoped Matrix.Norms.Operator
theorem w415429 {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] w427199 n ℝ) :
    HasStrictFDerivAt (fun z => v516306 n (exp (a z))) (v516306 n ∘ₗ a).toContinuousLinearMap 0 := v233583 a (v516306 n)
theorem w681559 {n : ℕ} (A : w427199 n ℝ) : (exp A).map ofReal = exp (A.map ofReal) :=
  map_exp (ofRealHom.mapMatrix (m := Fin n)) (continuous_id.matrix_map continuous_ofReal) A
end

theorem w955998 {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] w427199 n ℝ)
    (b : E →ₗ[ℝ] w295602 n ℂ) {Φ : w523590 n → w295602 n ℂ} {g : w523590 n} (e1 : v516306 n (exp (a 0)) = g) (w464246 : AnalyticAt ℂ Φ g)
    (s : ∀ ξ, ∃ p, fderiv ℂ Φ g (v516306 n (a p)) + b p = ξ) : Tendsto (fun p => v516306 n (exp (a p))) (𝓝 0) (𝓝 g) ∧
      ∀ U ∈ 𝓝 (0 : E), (fun p => Φ (v516306 n (exp (a p))) + b p) '' U ∈ 𝓝 (Φ g) := by
  subst e1
  have k := w415429 a
  have := FiniteDimensional.complete ℝ E
  have d : HasStrictFDerivAt (fun p => Φ (v516306 n (exp (a p))) + b p) _ 0 :=
    ((w464246.hasStrictFDerivAt.restrictScalars ℝ).comp 0 k).add b.toContinuousLinearMap.hasStrictFDerivAt
  refine ⟨k.continuousAt.tendsto, fun U u => ?_⟩
  have e := d.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 s)
  rw [b.map_zero, add_zero] at e
  rw [← e]
  exact image_mem_map u

section
variable {D : w063846} {y : w295602 D.n ℝ} (hy : y ∈ D.X)
include hy
theorem v527400 : D.pm y * D.w046811 y = -I • D.pm y := by
  have w915672 : D.w046811 y ^ 3 = -D.w046811 y := w178239 (connectedComponentIn_subset _ _ hy)
  rw [pm, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, w915672, ← pow_two, smul_comm (-I), smul_sub (-I), smul_smul,
    neg_mul, I_mul_I, neg_neg, one_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
theorem v638756 : D.pm y * (1 - D.pm y) = 0 := by
  nth_rw 2 [pm]
  rw [mul_sub, mul_one, mul_smul_comm, mul_sub, mul_smul_comm, pow_two, ← mul_assoc, v527400 hy, smul_mul_assoc, v527400 hy, smul_smul,
    smul_smul, ← sub_smul, smul_smul, neg_mul_neg, mul_neg, I_mul_I]
  norm_num
theorem w042049 {s : w295602 D.n ℝ} {ξ : w295602 D.n ℂ} (e : w059037 D ℝ y (((fun i => (ξ i).re) - ad D.L ℝ y *ᵥ fun i => (ξ i).im) - s) = 0) :
    D.pm y *ᵥ ξ = D.pm y *ᵥ v337716 s := by
  have w582664 : ∀ u v : w295602 D.n ℝ, v337716 (u - v) = v337716 u - v337716 v := fun u v => funext fun _ => ofReal_sub _ _
  have e2 := congrArg (fun v => D.pm y *ᵥ v337716 v) e
  have w694113 : v337716 (fun i => (ξ i).re) = ξ - I • v337716 fun i => (ξ i).im := funext fun i =>
    eq_sub_of_add_eq ((congrArg (_ + ·) (mul_comm _ _)).trans (re_add_im (ξ i)))
  have w033666 : ∀ v, D.pm y *ᵥ v337716 (ad D.L ℝ y *ᵥ v) = -I • D.pm y *ᵥ v337716 v := fun v => by
    rw [w801708, ← w108612, mulVec_mulVec, ← smul_mulVec, ← v527400 hy, w046811]
  simp only [w059037] at e2
  rwa [w033666, show v337716 (0 : w295602 D.n ℝ) = 0 from rfl, mulVec_zero, smul_eq_zero_iff_right (neg_ne_zero.2 I_ne_zero), w582664, w582664,
    mulVec_sub, mulVec_sub, w033666, w694113, mulVec_sub, mulVec_smul, neg_smul, sub_neg_eq_add, sub_add_cancel, sub_eq_zero] at e2
theorem inj (ch : w722121) (w109143 : w781405) {x x' : w295602 D.n ℝ} (hx : x ∈ D.X) (hx' : x' ∈ D.X) {η : w295602 D.n ℂ}
    (e : D.co y x' + (1 - D.pm y) *ᵥ η = D.co y x) : x = x' := by
  have c2 := ((ch D).1 y hy).2
  obtain ⟨-, a1, -, a2⟩ := (w109143 D).2.2 y hy
  have w023185 := congrArg (D.pm y *ᵥ ·) e
  simp only [mulVec_add, (c2 _ hx').1, (c2 x hx).1, mulVec_mulVec, v638756 hy, zero_mulVec, add_zero] at w023185
  have t : D.w062698 (D.co y x') y x := by rw [w023185]; exact (c2 x hx).2.1
  exact (a2 _ _ ((w109143 D).1 _ (a1 _ (c2 _ hx').1)) (c2 _ hx').2.1).1 x t
theorem w754151 (ch : w722121) (w109143 : w781405) (Z : w295602 D.n ℝ) {ξ : w295602 D.n ℂ} (h : v298013 D ((exp (ad D.L ℝ Z)).map ofReal) →
    ∃ y' ∈ Set.univ, w165337 D ((exp (ad D.L ℝ Z)).map ofReal) y y' ∧ D.co y y' = ξ) : D.co y (exp (ad D.L ℝ Z) *ᵥ y) = ξ := by
  have A : v298013 D ((exp (ad D.L ℝ Z)).map ofReal) := by
    rw [w681559, ← w108612]; exact ⟨isUnit_det_of_right_inverse (w755093 _), w206903 _⟩
  obtain ⟨y', -, t1, t2⟩ := h A
  rw [(((w109143 D).2.2 y hy).2.2.2 _ y' A t1).1 _ ⟨((ch D).2 Z).2 y hy, by rw [w801708, sub_self, mulVec_zero]⟩, t2]
end

theorem v807956 (ch : w722121) (w109143 : w781405) (w059429 : w943397) (D : w063846) (S : Submodule ℝ (w295602 D.n ℝ)) {y} (hy : y ∈ D.X)
    (h : ∀ v, ∃ s ∈ S, w059037 D ℝ y (v - s) = 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ x in 𝓝[D.X] y, ∃ Z ∈ S, ‖Z‖ < ε ∧ x = exp (ad D.L ℝ Z) *ᵥ y := by
  obtain ⟨Φ, w464246, w976041, o⟩ := w059429 D y hy y hy
  obtain ⟨a, ha⟩ : ∃ a : S × w295602 D.n ℂ →ₗ[ℝ] w427199 D.n ℝ, ∀ p, a p = ad D.L ℝ p.1 :=
    ⟨w447472 D.L ℝ ∘ₗ S.subtype ∘ₗ LinearMap.fst ℝ _ _, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : S × w295602 D.n ℂ →ₗ[ℝ] w295602 D.n ℂ, ∀ p, b p = (1 - D.pm y) *ᵥ p.2 :=
    ⟨(1 - D.pm y).mulVecLin.restrictScalars ℝ ∘ₗ LinearMap.snd ℝ _ _, fun _ => rfl⟩
  have e1 : v516306 D.n (exp (a 0)) = (1 : w427199 D.n ℂ) := by
    rw [map_zero, NormedSpace.exp_zero]; exact Matrix.map_one _ ofReal_zero ofReal_one
  obtain ⟨t, u⟩ := w955998 a b e1 w464246 fun ξ => by
    obtain ⟨s, hs, e⟩ := h ((fun i => (ξ i).re) - ad D.L ℝ y *ᵥ fun i => (ξ i).im)
    refine ⟨(⟨s, hs⟩, ξ), ?_⟩
    rw [ha, hb, show v516306 D.n (ad D.L ℝ s) = ad D.L ℂ (v337716 s) from (w108612 s).symm, w976041 _ rfl, ← w042049 hy e, sub_mulVec, one_mulVec,
      add_sub_cancel]
  have q : ∀ᶠ p in 𝓝 (0 : S × w295602 D.n ℂ), D.co y (exp (ad D.L ℝ p.1) *ᵥ y) = Φ (v516306 D.n (exp (a p))) :=
    (t.eventually (o _ univ_mem)).mono fun p hp => by
      rw [ha] at hp ⊢
      exact w754151 hy ch w109143 _ hp
  have z : Φ (1 : w427199 D.n ℂ) = D.co y y := by
    rw [← e1, ← q.self_of_nhds, Prod.fst_zero, ZeroMemClass.coe_zero, w611040, NormedSpace.exp_zero, one_mulVec]
  replace u := u _ (q.and (continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
    (show ‖(0 : S)‖ < ε by simpa using ε0)))
  rw [z] at u
  filter_upwards [((ch D).1 y hy).1 y hy u, self_mem_nhdsWithin] with x hx w295574
  obtain ⟨p, ⟨x1, w838305⟩, w862646⟩ := hx
  exact ⟨p.1, p.1.2, w838305, inj hy ch w109143 w295574 (((ch D).2 p.1).2 y hy) (η := p.2) (by rw [x1, ← hb]; exact w862646)⟩

theorem w840543 : w064184 := by
  intro ch w109143 w059429 _ D S h
  refine ⟨fun y hy ε => v807956 ch w109143 w059429 D S hy (h y hy), fun p hp x hx y hy =>
    isPreconnected_connectedComponentIn.induction₂' (fun x y => p x → p y) (fun x hx => ?_)
      (fun _ _ _ _ _ _ a b => b ∘ a) hx hy⟩
  filter_upwards [v807956 ch w109143 w059429 D S hx (h x hx) one_pos, self_mem_nhdsWithin] with y ⟨Z, z, _, e⟩ w362432
  refine ⟨fun a => e ▸ hp x hx Z z a, fun a => ?_⟩
  have := hp y w362432 _ (neg_mem z) a
  rwa [e, mulVec_mulVec, w846479, mul_eq_one_comm.1 (w755093 _), one_mulVec] at this

end w581521.N.w490972
