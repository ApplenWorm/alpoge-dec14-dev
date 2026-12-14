import P.M61239

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace w675311.w776185.v014580
variable {n : ℕ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem v989340 (L : E n →L[ℝ] F) (w : E n) : L w = ∑ k, (((w k).re : ℂ) • L (Pi.single k 1) + ((w k).im : ℂ) • L (Pi.single k I)) := by
  conv_lhs => rw [← Finset.univ_sum_single w, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_smul, coe_smul, ← map_smul, ← map_smul, ← map_add, ← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
  simp
theorem exp (L : E n →L[ℝ] F) (w : E n) :
    (1 / 2 : ℂ) • (L w + I • L (I • w)) = ∑ k, starRingEnd ℂ (w k) • (1 / 2 : ℂ) • (L (Pi.single k 1) + I • L (Pi.single k I)) := by
  rw [v989340 L w, v989340 L (I • w), Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : starRingEnd ℂ (w k) = (w k).re - (w k).im * I := Complex.ext (by simp) (by simp)
  rw [e, Pi.smul_apply, smul_eq_mul, I_mul_re, I_mul_im, ofReal_neg]
  match_scalars
  · ring
  · linear_combination ((w k).im / 2 : ℂ) * I_mul_I
theorem v957874 {f : E n → F} {y : E n} (h : DifferentiableAt ℝ f y) : DifferentiableAt ℂ f y ↔ ∀ w, fderiv ℝ f y (I • w) = I • fderiv ℝ f y w := by
  rw [differentiableAt_iff_restrictScalars ℝ h]
  generalize fderiv ℝ f y = L
  refine ⟨by rintro ⟨g, rfl⟩ w; exact g.map_smul I w, fun k => ⟨⟨⟨⟨L, L.map_add⟩, fun c w => ?_⟩, L.continuous⟩, rfl⟩⟩
  change L (c • w) = c • L w
  conv_lhs => rw [← re_add_im c, add_smul, mul_smul, coe_smul, coe_smul, map_add, map_smul, map_smul, k, ← coe_smul, ← coe_smul, ← mul_smul, ← add_smul, re_add_im]
theorem w755921 (a b : F) : (1 / 2 : ℂ) • (a + I • b) = 0 ↔ b = I • a := by
  rw [smul_eq_zero_iff_right (by norm_num)]
  constructor
  · intro h
    rw [eq_neg_of_add_eq_zero_left h, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
  · rintro rfl
    rw [smul_smul, I_mul_I, neg_smul, one_smul, add_neg_cancel]
theorem v054026 {f : E n → F} {y : E n} (h : DifferentiableAt ℝ f y) : DifferentiableAt ℂ f y ↔ ∀ k, v024928 k f y = 0 := by
  rw [v957874 h]
  refine ⟨fun a k => (w755921 _ _).2 (by rw [← a, ← Pi.single_smul, smul_eq_mul, mul_one]), fun a w => (w755921 _ _).1 ?_⟩
  rw [exp]
  exact Finset.sum_eq_zero fun k _ => (congrArg _ (a k)).trans (smul_zero _)
end
theorem w233357 (L : E n →L[ℝ] E n) (w : E n) : v034485 L w = (1 / 2 : ℂ) • (L w + I • L (I • w)) := by
  have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp
  rw [this, coe_smul]
  rfl
theorem w393737 {W : E n → E n} {y : E n} (h : DifferentiableAt ℝ W y) : (DifferentiableAt ℂ W y ↔ v034485 (fderiv ℝ W y) = 0) ∧
    (DifferentiableAt ℂ W y ↔ w368574 (fderiv ℝ W y)) ∧ ∀ w, v034485 (fderiv ℝ W y) w = ∑ k, starRingEnd ℂ (w k) • v024928 k W y :=
  ⟨(v957874 h).trans ⟨fun a => ContinuousLinearMap.ext fun w => (w233357 _ w).trans ((w755921 _ _).2 (a w)), fun a w => (w755921 _ _).1 ((w233357 _ w).symm.trans (by rw [a]; rfl))⟩,
    v957874 h, fun w => (w233357 _ w).trans (exp _ w)⟩
theorem w676138 (φ : E n → ℂ) (y : E n) : fderiv ℝ φ y = ∑ k, (w044465 k φ y • w833574 k + v024928 k φ y • w391106 (w833574 k)) := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [v989340 _ w, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : starRingEnd ℂ (w k) = (w k).re - (w k).im * I := Complex.ext (by simp) (by simp)
  change _ = w044465 k φ y * w k + v024928 k φ y * starRingEnd ℂ (w k)
  rw [e]
  nth_rewrite 3 [← re_add_im (w k)]
  simp only [w044465, v024928, smul_eq_mul]
  linear_combination ((w k).im * fderiv ℝ φ y (Pi.single k I)) * I_mul_I

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V)
def w475032 : (E n →L[ℝ] V) →+ V := .mk' (fun T => ∑ j, G.a j ((1 / 2 : ℂ) • (T (Pi.single j 1) - I • T (Pi.single j I))) +
    ∑ j, G.b j ((1 / 2 : ℂ) • (T (Pi.single j 1) + I • T (Pi.single j I)))) fun T T' => by
  simp only [ContinuousLinearMap.add_apply, smul_add, smul_sub, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel
theorem w117276 (f : E n → V) (y : E n) : G.w544493 f y = w475032 G (fderiv ℝ f y) := rfl
theorem w264436 {ι : Type} [Fintype ι] {f : ι → E n → V} {y : E n} (h : ∀ i, ContDiffAt ℝ ∞ (f i) y) : G.w544493 (fun z => ∑ i, f i z) y = ∑ i, G.w544493 (f i) y := by
  rw [w117276, fderiv_fun_sum fun i _ => (h i).differentiableAt (by simp), map_sum]
  rfl
theorem v510590 (A : V →L[ℂ] V) {f : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => A (f z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem w384715 (g : w427199 n) (u : V) : G.L g u = ∑ p : Fin n × Fin n, (I * g p.1 p.2) • G.a p.1 (G.b p.2 u) := by
  simp [w451715.L, Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
theorem ac (ξ ζ : E n →L[ℝ] ℂ) (u : V) : G.e ξ (G.e ζ u) = -G.e ζ (G.e ξ u) := eq_neg_of_add_eq_zero_left (congrArg (· u) (G.w221971 ξ ζ))
theorem w410163 (c : Fin n → ℂ) (u : V) : G.e (∑ j, c j • w833574 j) u = ∑ j, c j • G.a j u := by simp [w451715.a]

variable [FiniteDimensional ℂ V] (dl : w143577)
include dl
theorem v426578 (ξ : E n →L[ℝ] ℂ) {f : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ f y) : G.w544493 (fun z => G.e ξ (f z)) y = -G.e ξ (G.w544493 f y) := by
  simpa only [ξ.fderiv] using ((dl n V G f y h).2.2.2.2.2.2.2.2.2.1 ξ ξ.contDiff.contDiffAt).2
theorem v983668 {φ : E n → ℂ} {f : E n → V} {y : E n} (a : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    G.w544493 (fun z => φ z • f z) y = φ y • G.w544493 f y + G.e (fderiv ℝ φ y) (f y) := ((dl n V G f y h).2.2.2.2.2.2.2.2.2.1 φ a).1
theorem v122109 {g : w427199 n} {θ : E n → Fin n → ℂ} {y : E n} (a : ContDiffAt ℝ ∞ θ y)
    (b : ∀ j k, v024928 k (fun z => θ z j) y = g j k ∧ w044465 k (fun z => θ z j) y = w044465 j (fun z => θ z k) y) {f : E n → V} (h : ContDiffAt ℝ ∞ f y) :
    G.w544493 (fun z => G.e (∑ j, θ z j • w833574 j) (f z)) y + G.e (∑ j, θ y j • w833574 j) (G.w544493 f y) = I • G.L g (f y) := by
  have a' := contDiffAt_pi.1 a
  simp only [w410163]
  rw [w264436 G (f := fun j z => θ z j • G.a j (f z)) fun j => (a' j).smul (v510590 _ h), ← Finset.sum_add_distrib, w384715, Finset.smul_sum, Fintype.sum_prod_type]
  have z : ∑ j, ∑ k, w044465 k (fun z => θ z j) y • G.a k (G.a j (f y)) = 0 := by
    refine (smul_eq_zero_iff_right (two_ne_zero' ℂ)).1 ?_
    rw [two_smul]
    nth_rewrite 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by rw [(b j k).2, w451715.a, w451715.a, ac G (w833574 j), smul_neg, neg_add_cancel]
  rw [← zero_add (∑ j, ∑ k, _), ← z, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [v983668 G dl (a' j) (v510590 _ h), w451715.a, v426578 G dl _ h, w676138, smul_neg, neg_add_cancel_comm, map_sum, ContinuousLinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add, map_smul, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, (b j k).1, ac G (w391106 _), smul_smul,
    ← mul_assoc, I_mul_I, neg_one_mul, neg_smul, smul_neg]
  rfl
theorem v224196 {g : E n → w427199 n} {y : E n} (a : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) {f : E n → V} (h : ContDiffAt ℝ ∞ f y) : G.w544493 (fun z => G.L (g z) (f z)) y =
    G.L (g y) (G.w544493 f y) + ∑ p : Fin n × Fin n, G.e (fderiv ℝ (fun z => I * g z p.1 p.2) y) (G.a p.1 (G.b p.2 (f y))) := by
  simp only [w384715]
  rw [w264436 G (f := fun (p : Fin n × Fin n) z => (I * g z p.1 p.2) • G.a p.1 (G.b p.2 (f z))) fun p => (contDiffAt_const.mul (a p.1 p.2)).smul (v510590 _ (v510590 _ h)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [v983668 G dl (contDiffAt_const.mul (a p.1 p.2)) (v510590 _ (v510590 _ h)), w451715.a, v426578 G dl _ (v510590 _ h), w451715.b, v426578 G dl _ h, map_neg, neg_neg]
theorem w250974 (g : E n → w427199 n) (θ : E n → Fin n → ℂ) (y₀ : E n) (p : w693941 g θ y₀) : ∀ᶠ y in 𝓝 y₀,
    (∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) ∧ ∀ f : E n → V, ContDiffAt ℝ ∞ f y →
      G.w544493 (fun z => G.e (∑ j, θ z j • w833574 j) (f z)) y + G.e (∑ j, θ y j • w833574 j) (G.w544493 f y) = I • G.L (g y) (f y) ∧
      G.w544493 (fun z => G.L (g z) (f z)) y = G.L (g y) (G.w544493 f y) := by
  filter_upwards [Eventually.eventually_nhds p] with y q
  obtain ⟨a, b⟩ := q.self_of_nhds
  have s : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y := fun j k => by
    have d : ContDiffAt ℝ ∞ (fderiv ℝ fun z => θ z j) y := (contDiffAt_pi.1 a j).fderiv_right (by simp)
    exact (((d.clm_apply contDiffAt_const).add ((d.clm_apply contDiffAt_const).const_smul I)).const_smul (1 / 2 : ℂ)).congr_of_eventuallyEq
      (q.mono fun z h => (h.2 j k).1.symm)
  refine ⟨s, fun f h => ⟨v122109 G dl a b h, ?_⟩⟩
  have c0 : ∀ z, G.w544493 (fun _ => f y) z = 0 := fun z => by rw [w117276, fderiv_fun_const, Pi.zero_apply, map_zero]
  have t := v224196 G dl s (f := fun _ => f y) contDiffAt_const
  have w942729 : ContDiffAt ℝ ∞ (fun z => G.e (∑ j, θ z j • w833574 j) (f y)) y := by
    simp only [w410163]
    exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 a j).smul contDiffAt_const
  obtain ⟨d1, d2, d3, -⟩ := dl n V G _ y w942729
  have e : (fun z => G.L (g z) (f y)) =ᶠ[𝓝 y] fun z => -I • G.w544493 (fun z => G.e (∑ j, θ z j • w833574 j) (f y)) z := q.mono fun z u => by
    have := v122109 G dl u.1 u.2 (f := fun _ => f y) contDiffAt_const
    rw [c0, map_zero, add_zero] at this
    simp only [this, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
  rw [w117276, e.fderiv_eq, ← w117276, v983668 G dl (φ := fun _ => -I) (f := G.w544493 _) contDiffAt_const (d1.add d2), d3, c0, fderiv_fun_const] at t
  simp only [smul_zero, Pi.zero_apply, map_zero, ContinuousLinearMap.zero_apply, zero_add] at t
  rw [v224196 G dl s h, ← t, add_zero]

end w675311.w776185.v014580
