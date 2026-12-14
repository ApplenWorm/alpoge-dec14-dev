import P.M73067
import P.M41291
import P.M82318
import P.M58449
import P.M72342
import P.M27141
import P.M83225

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace w581521.w209888.w543396
open Matrix Complex Filter Topology w581521.L
variable {D : w063846} {x y : w295602 D.n ℝ} {g : w427199 D.n ℝ}

theorem w243478 (h : w954675 D.L g) (y : w295602 D.n ℝ) : D.pm (g *ᵥ y) * g.map ofReal = g.map ofReal * D.pm y := by
  refine N.w019269.w812872 ?_
  rw [N.w019269.w307075, N.w019269.w307075]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (h y).symm).trans (Matrix.map_mul (f := ofRealHom)))
theorem w671750 (ch : N.w722121) (h : w964983.w379299 D g) (hx : x ∈ D.X) (e : g *ᵥ x = x) (hy : y ∈ D.X) :
    D.co x (g *ᵥ y) = g.map ofReal *ᵥ D.co x y := by
  have a := w243478 h.1.2 x
  have b := w243478 h.1.2 y
  have c := w801708 g x
  rw [e] at a c
  have d := (((ch D).1 x hx).2 y hy).2.2.1.isUnit
  have d' := (((ch D).1 x hx).2 _ (h.2 y hy)).2.2.1.isUnit
  have k : (D.pm (g *ᵥ y) * D.pm x + (1 - D.pm (g *ᵥ y)) * (1 - D.pm x)) * g.map ofReal =
      g.map ofReal * (D.pm y * D.pm x + (1 - D.pm y) * (1 - D.pm x)) := by
    linear_combination (norm := noncomm_ring) 2 * D.pm (g *ᵥ y) * a + 2 * b * D.pm x - a - b
  rw [w063846.co, w063846.co, mulVec_smul]
  conv_lhs => rw [c, mulVec_mulVec _ (D.pm _), b, ← mul_nonsing_inv_cancel_right _ (g.map ofReal) d, ← k]
  simp only [mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_left _ _ d']
theorem w955998 {e : ℕ} {κ : Type} [Fintype κ] {F : (Fin e → ℂ) → κ → ℂ} (a : AnalyticAt ℂ F 0)
    (i : Function.Injective (fderiv ℂ F 0)) (L : (Fin e → ℂ) →L[ℂ] Fin e → ℂ) (l : ∀ w, L w = w → w = 0) :
    ∃ I : Fin e → κ, 𝓝 0 ≤ (𝓝 0).map fun w j => F w (I j) - F (L w) (I j) := by
  classical
  have d := a.hasStrictFDerivAt.sub (HasStrictFDerivAt.comp (g' := fderiv ℂ F 0) (f := L) 0
    (by rw [map_zero]; exact a.hasStrictFDerivAt) L.hasStrictFDerivAt)
  obtain ⟨I, h⟩ := w228282.w468798.w872726 (fun k => ((ContinuousLinearMap.proj k).comp
    (fderiv ℂ F 0 - (fderiv ℂ F 0).comp L) : (Fin e → ℂ) →L[ℂ] ℂ).toLinearMap) fun z t =>
      l z (i (sub_eq_zero.1 (funext t))).symm
  have := (hasStrictFDerivAt_pi.2 fun j => hasStrictFDerivAt_pi'.1 d (I j)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2
    (LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 fun z t => h z (congrFun t))))
  simp only [Pi.sub_apply, Function.comp_apply, map_zero, sub_self] at this
  exact ⟨I, this.ge⟩

theorem w895915 (ch : N.w722121) (w109143 : N.w781405) (w557745 : N.w943397) (w924829 : F.w311857) (c2 : w240050.w599659) (w457948 : v783488.v824674) : w557007 := by
  intro D M κ _ θ 𝒯 _ _ B V x δ i₀ o iso fx mp hd n
  have hx := o.1
  have w425014 := w240050.w769822.w930330.1 iso
  obtain ⟨K⟩ := c2 D
  obtain ⟨J⟩ := c2 (w964983.P.w744003 hx)
  obtain ⟨-, -, -, -, -, w247127, w187560, -⟩ := w924829 D V x o
  have w630743 : ∀ v ∈ J.Ω, J.pt v ∈ D.X ∧ D.co x (J.pt v) = J.B *ᵥ v := fun v m => ⟨w964983.P.w088943 hx ▸ (J.bij.1 v m).1, J.tow122178.co m⟩
  have w367541 : ∀ y ∈ D.X, J.A *ᵥ D.co x y ∈ J.Ω ∧ J.pt (J.A *ᵥ D.co x y) = y := fun y m => by
    obtain ⟨a, b, c⟩ := J.bij.2 y ((w964983.P.w088943 hx).symm ▸ m)
    rw [show D.co x y = _ from c.symm, mulVec_mulVec, J.w085426.1, one_mulVec]
    exact ⟨a, b⟩
  obtain ⟨w617143, w020316⟩ := w367541 x hx
  rw [show D.co x x = 0 by rw [w063846.co, show D.pm x *ᵥ v337716 x = 0 from N.w019269.w122675 (w567354 _), mulVec_zero, smul_zero],
    mulVec_zero] at w617143 w020316
  have sl : ∀ ξ ∈ D.slice V x, D.pm x *ᵥ ξ = ξ := by
    rintro _ ⟨-, ξ, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, w628068 (w915505 hx)]
  have w353116 : ∀ (α : w427199 D.n ℚ) (φ : ℂ →ₗ[ℚ] ℚ) ξ, φ ∘ ((w343542 α).map ofReal *ᵥ ξ) = α *ᵥ (φ ∘ ξ) := fun α φ ξ =>
    funext fun i => by simp [w343542, mulVec, dotProduct, ← Rat.smul_def]
  have st : ∀ ξ ∈ D.slice V x, ((w343542 δ).map ofReal).mulVecLin ξ ∈ D.slice V x := fun ξ m =>
    ⟨w101330.2 fun φ => (w353116 δ φ ξ).symm ▸ mp.le ⟨_, w101330.1 m.1 φ, rfl⟩, ((w343542 δ).map ofReal).mulVecLin ξ, by
      have := w243478 w425014.1.2 x
      rw [show w343542 δ *ᵥ x = x from fx] at this
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, this, ← mulVec_mulVec, sl ξ m]⟩
  let b := (Module.finBasisOfFinrankEq ℂ _ w187560).equivFun
  obtain ⟨T, hT⟩ : ∃ T : (Fin (D.w457948 V x) → ℂ) →L[ℂ] w295602 D.n ℂ, ∀ w, T w = b.symm w :=
    ⟨LinearMap.toContinuousLinearMap ((D.slice V x).subtype ∘ₗ b.symm.toLinearMap), fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : (Fin (D.w457948 V x) → ℂ) →L[ℂ] Fin (D.w457948 V x) → ℂ, ∀ w, T (L w) = (w343542 δ).map ofReal *ᵥ T w :=
    ⟨LinearMap.toContinuousLinearMap (b.toLinearMap ∘ₗ LinearMap.restrict _ st ∘ₗ b.symm.toLinearMap), fun w => by
      rw [hT, hT]; exact congrArg Subtype.val (b.symm_apply_apply _)⟩
  have t1 : ∀ w, T w ∈ D.slice V x := fun w => hT w ▸ (b.symm w).2
  have t2 : Function.Injective T := fun w w' e => b.symm.injective (Subtype.ext (by rwa [hT, hT] at e))
  let A := (LinearMap.toContinuousLinearMap J.A.mulVecLin).comp T
  have a0 : ∀ᶠ w in 𝓝 0, J.pt (A w) ∈ D.X ∧ D.co x (J.pt (A w)) = T w := (A.continuous.continuousAt.eventually
    (J.op.1.mem_nhds ((map_zero A).symm ▸ w617143))).mono fun w m => (w630743 _ m).imp_right fun e => e.trans
      ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ T w) J.w085426.2).trans (sl _ (t1 w))))
  obtain ⟨w456038, w475049, w303567⟩ := K.bij.2 x hx
  obtain ⟨τ, a1, a2, a3⟩ : ∃ τ : (Fin (D.w457948 V x) → ℂ) → Fin K.N → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = K.cd x ∧
      ∀ᶠ w in 𝓝 0, K.pt (τ w) = J.pt (A w) := by
    have e : ∀ y ∈ D.X, K.A *ᵥ D.co D.y₀ y = K.cd y := fun y m => by
      rw [← (K.bij.2 y m).2.2, mulVec_mulVec, K.w085426.1, one_mulVec]
    exact ⟨fun w => K.A *ᵥ D.co D.y₀ (J.pt (A w)), ((LinearMap.toContinuousLinearMap K.A.mulVecLin).analyticAt _).comp
      ((w035694.w341602 ch w109143 w557745 J.tow122178 ((w964983.P.w088943 hx).symm ▸ w964983.P.w350410) w617143).comp_of_eq (A.analyticAt 0) (map_zero A)),
      by simp only [map_zero, w020316, e x hx], a0.mono fun w m => by simp only [e _ m.1, (K.bij.2 _ m.1).2.1]⟩
  have cp : ∀ {ι : Type} [Fintype ι] (R : (Fin K.N → ℂ) → ι → ℂ), AnalyticAt ℂ R (K.cd x) →
      fderiv ℂ (R ∘ τ) 0 = (fderiv ℂ R (K.cd x)).comp (fderiv ℂ τ 0) := fun R a =>
    a2 ▸ fderiv_comp 0 (a2.symm ▸ a.differentiableAt) a1.differentiableAt
  have w674330 : Function.Injective (fderiv ℂ τ 0) := fun u v e => t2 (by
    rw [← T.fderiv (x := 0), ← EventuallyEq.fderiv_eq (f₁ := (fun v => D.co x (K.pt v)) ∘ τ) ((a0.and a3).mono fun w m =>
      (congrArg _ m.2).trans m.1.2), cp _ (w035694.w341602 ch w109143 w557745 K.tow122178 hx w456038)]
    exact congrArg (fderiv ℂ _ (K.cd x)) e)
  obtain ⟨-, -, -, -, w499379⟩ := w457948 D K.tow122178
  have w464246 := fun k => (w499379 _).1 (B.w499379 k).1
  have ar : ∀ k, AnalyticAt ℂ (fun v => w810138.F.v343061 θ i₀ (K.pt v) k) (K.cd x) := fun k =>
    (w464246 k _ w456038).div (w464246 i₀ _ w456038) (w475049.symm ▸ n)
  obtain ⟨f, w399631⟩ := v783488.w667821 B w464246 w456038 (w475049.symm ▸ n)
  have w376235 := analyticAt_pi_iff.2 fun p => ar (f p)
  obtain ⟨I, h⟩ := w955998 (w376235.comp_of_eq a1 a2) (by rw [cp _ w376235]; exact w399631.comp w674330) L fun w e => t2 (by
    have s : T w ∈ v015092 (V ⊓ LinearMap.ker (δ - 1).mulVecLin) := w101330.2 fun φ => ⟨w101330.1 (t1 w).1 φ, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, ← w353116, ← hL, e, one_mulVec, sub_self]⟩
    rw [map_zero, ← sl _ (t1 w)]
    refine N.w019269.w122675 ((Submodule.span_le (p := LinearMap.ker (D.w046811 x).mulVecLin)).2 (Set.image_subset_iff.2 fun a m => ?_) s)
    exact (w427907 x _).trans ((congrArg v337716 (hd a m.1 (sub_eq_zero.1 (by
      simpa only [mulVecLin_apply, sub_mulVec, one_mulVec] using LinearMap.mem_ker.1 m.2)))).trans (funext fun _ => rfl)))
  have w731930 : Tendsto (fun w => J.pt (A w)) (𝓝 0) (𝓝[D.v460018 V x] x) := tendsto_nhdsWithin_iff.2 ⟨by
    simpa only [map_zero, w020316, Function.comp_def] using (((J.w464246.1 _ w617143).continuousAt.comp_of_eq A.continuous.continuousAt
      (map_zero A))).tendsto, a0.mono fun w m => (w247127 _ m.1).2 (m.2.symm ▸ t1 w)⟩
  refine ⟨f ∘ I, h.trans ((map_congr ?_).trans_le (map_mono w731930))⟩
  filter_upwards [a0, a3, (L.continuous.tendsto' 0 0 (map_zero L)).eventually a3] with w m e e'
  have := (w367541 _ (w425014.2 _ m.1)).2
  rw [w671750 ch w425014 hx fx m.1, m.2, ← hL] at this
  simp only [Function.comp_def, e, e'.trans this]
  rfl

end w581521.w209888.w543396
