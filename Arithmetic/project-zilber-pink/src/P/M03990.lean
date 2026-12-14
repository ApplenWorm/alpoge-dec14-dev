import P.M96109

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w298079
open Matrix Complex Filter Topology NormedSpace
open w581521.N (v298013 w165337 w781405 w722121)
open w581521.N.w019269 (w508730 w863079 w356276 w402188 w165106 v449048)
open w581521.w964983.P (w350410 w667821 E w984706)
open w581521.v783488.w690583 (w841018)
variable {D : w063846} {x y : w295602 D.n ℝ} {ξ η Z Z' : w295602 D.n ℂ} {G : w427199 D.n ℂ}

def w797567 (A B : w427199 D.n ℂ) : N.w523590 D.n →L[ℂ] N.w523590 D.n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => of.symm (A * of M * B)
      map_add' := fun M N => (congrArg (· * B) (mul_add A (of M) (of N))).trans (add_mul _ _ _)
      map_smul' := fun c M => (congrArg (· * B) (Matrix.mul_smul A c (of M))).trans (Matrix.smul_mul _ _ _) }
theorem w091625 (A B M : w427199 D.n ℂ) : w797567 A B M = (A * M * B : w427199 D.n ℂ) := rfl
section
open scoped Matrix.Norms.Operator
theorem w051797 (A : w427199 D.n ℂ) : HasDerivAt (F := N.w523590 D.n) (fun t : ℂ => (exp (t • A) : w427199 D.n ℂ)) A 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have := (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_smul_const A (0 : ℂ))
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
    exact this
end
open scoped Matrix.Norms.Elementwise
theorem w482450 (Z : w295602 D.n ℂ) : ∃ γ : ℂ → w427199 D.n ℂ, γ 0 = 1 ∧ (∀ t, v298013 D (γ t)) ∧
    HasDerivAt (F := N.w523590 D.n) γ (ad D.L ℂ Z) 0 :=
  ⟨fun t => exp (t • ad D.L ℂ Z), by simp only [zero_smul, NormedSpace.exp_zero], fun t => by
    simp only [← L.w758509]
    exact ⟨isUnit_det_of_right_inverse (L.w755093 _), L.w206903 _⟩, w051797 _⟩
theorem w598952 : D.co x x = 0 := by
  rw [w063846.co, show D.pm x *ᵥ v337716 x = 0 from N.w019269.w122675 (N.w019269.w567354 _), mulVec_zero, smul_zero]
theorem w043041 : D.e2 0 = 1 := by rw [w063846.e2, L.w611040]; simp
theorem w896855 (G : w427199 D.n ℂ) (x : w295602 D.n ℝ) : D.w825404 G x = D.w825404 (G * E D x) D.y₀ := by
  rw [w063846.w825404, w063846.w825404, w598952, w043041, mul_one, mul_assoc _ G]
theorem w621604 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {A : F → w427199 D.n ℂ} {p : F} (h : w508730 (w356276 p) A)
    (x : w295602 D.n ℝ) : AnalyticAt ℂ (fun q => D.w825404 (A q) x) p :=
  w841018.det (𝕜 := ℂ) (((((w508730.const _).mul h).mul (w508730.const _)).mul (w508730.const _)).add (w508730.const _))

variable (ch : w722121) (w109143 : w781405)
include ch w109143
theorem w873905 {γ : ℂ → w427199 D.n ℂ} (h0 : γ 0 = 1) (h : HasDerivAt (F := N.w523590 D.n) γ (ad D.L ℂ Z) 0) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.w825404 (γ t) x) (la D Z (D.co D.y₀ x)) 0 := by
  obtain ⟨A, a, b⟩ := w384966 (n := D.n)
  have := a.comp_hasDerivAt_of_eq 0 (((w797567 (D.v132842 D.y₀) (E D x * D.v132842 D.y₀)).hasFDerivAt.comp_hasDerivAt 0 h).add_const
    (1 - D.v132842 D.y₀ : w427199 D.n ℂ)) (Eq.trans (by rw [h0, mul_one, ← mul_assoc, (w667821 ch w109143 hx).2.2, w964983.P.w529629 w350410, add_sub_cancel])
      (congrArg (fun M : w427199 D.n ℂ => M + (1 - D.v132842 D.y₀)) (w091625 _ _ (γ 0)).symm))
  exact (this.congr_deriv ((congrArg A (w091625 _ _ _)).trans (b _))).congr_of_eventuallyEq
    (Eventually.of_forall fun t => congrArg (fun M : w427199 D.n ℂ => det (M + (1 - D.v132842 D.y₀)))
      ((mul_assoc _ _ _).trans (w091625 _ _ _).symm))
theorem w112052 (hx : x ∈ D.X) (a : v298013 D G) : w165337 D G x y ↔ w165337 D (G * E D x) D.y₀ y :=
  (((w109143 D).2.2 _ w350410).2.2.2 _ _ (w667821 ch w109143 hx).1 (w667821 ch w109143 hx).2.1).2.1 _ _ a

variable (w557745 : N.w943397)
include w557745
theorem v718188 (a : v298013 D G) (t : w165337 D G D.y₀ y) : ∃ Ψ : N.w523590 D.n → w295602 D.n ℂ, AnalyticAt ℂ Ψ G ∧
    (∀ Z, fderiv ℂ Ψ G (ad D.L ℂ Z * G : w427199 D.n ℂ) = V D Z (D.co D.y₀ y)) ∧
    ∀ O ∈ 𝓝[D.X] y, ∀ᶠ M in 𝓝 G, v298013 D M → ∃ y' ∈ O, w165337 D M D.y₀ y' ∧ D.co D.y₀ y' = Ψ M := by
  obtain ⟨Φ, w079063, b, h⟩ := w557745 D _ w350410 _ w350410
  obtain ⟨_, -, -, h'⟩ := w557745 D _ w350410 _ t.1
  have hy := t.1
  have i := w535235 ch hy
  have i' := mul_eq_one_comm.1 i
  obtain ⟨c1, c2, -⟩ := w667821 ch w109143 hy
  have w915672 := v449048 c1 i'
  have u := mul_nonsing_inv _ a.1
  have e : w797567 (D.e2 (-D.co D.y₀ y)) (G⁻¹ * E D y) G = (1 : w427199 D.n ℂ) := by
    rw [w091625, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1, i]
  have m := fun x hx G y a t => (((w109143 D).2.2 x hx).2.2.2 G y a t).2.1
  refine ⟨fun M => D.co D.y₀ y + Φ (w797567 (D.e2 (-D.co D.y₀ y)) (G⁻¹ * E D y) M),
    analyticAt_const.add (w079063.comp_of_eq (ContinuousLinearMap.analyticAt _ _) e), fun Z => ?_, fun O hO => ?_⟩
  · have hf := (congrArg (HasFDerivAt Φ (fderiv ℂ Φ (1 : w427199 D.n ℂ))) e).mpr w079063.differentiableAt.hasFDerivAt
    refine (DFunLike.congr_fun ((hf.comp _ (w797567 _ _).hasFDerivAt).const_add _).fderiv _).trans
      ((congrArg (fderiv ℂ Φ (1 : w427199 D.n ℂ)) (?_ : D.e2 _ * (_ * G) * (G⁻¹ * E D y) = ad D.L ℂ _)).trans (b _ rfl))
    rw [mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, w915672.2, mul_assoc, i, mul_one]
  have t1 : Tendsto (fun M : w427199 D.n ℂ => D.e2 (-D.co D.y₀ y) * M * (G⁻¹ * E D y)) (𝓝 G) (𝓝 1) :=
    Continuous.tendsto' ((continuous_const.mul continuous_id).mul continuous_const) _ _ ((w091625 _ _ _).symm.trans e)
  have t2 : Tendsto (fun M : w427199 D.n ℂ => M * G⁻¹) (𝓝 G) (𝓝 1) :=
    Continuous.tendsto' (continuous_id.mul continuous_const) _ _ u
  filter_upwards [t1.eventually (h _ univ_mem), t2.eventually (h' O hO)] with M w087246 w105579 w243174
  have a1 := w165106 (w165106 w915672 w243174) (w165106 (v449048 a u) c1)
  have a2 := w165106 w243174 (v449048 a u)
  obtain ⟨z, -, w223984, y2⟩ := w087246 a1
  obtain ⟨y', o, t', -⟩ := w105579 a2
  refine ⟨y', o, nonsing_inv_mul_cancel_right _ M a.1 ▸ (m _ w350410 _ _ a t _ _ a2).1 t',
    (w098012 ch ((w112052 ch w109143 w223984.1 c1).1 ((m _ w350410 _ _ a1 w223984 _ _ c1).2 ?_)) ?_ ?_).trans
      (congrArg (_ + ·) (y2.trans (congrArg Φ (w091625 _ _ _).symm)))⟩
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, i', one_mul]
    exact (w112052 ch w109143 hy a2).1 t'
  · rw [← mulVec_mulVec, w874921 (w073250 ch w223984.1), mulVec_add, mulVec_smul, w874921 (w073250 ch hy), w000978 (w073250 ch hy) (w073250 ch w223984.1),
      smul_add, add_assoc]
  · rw [mulVec_add, w073250 ch hy, w073250 ch w223984.1]
theorem v239065 {γ : ℂ → w427199 D.n ℂ} (w586492 : γ 0 = 1) (ga : ∀ s, v298013 D (γ s)) (w113447 : HasDerivAt (F := N.w523590 D.n) γ (ad D.L ℂ Z) 0)
    (hx : x ∈ D.X) : ∃ c : ℂ → w295602 D.n ℂ, D.co D.y₀ x = c 0 ∧ HasDerivAt c (V D Z (D.co D.y₀ x)) 0 ∧
      ∀ O ∈ 𝓝[D.X] x, ∀ᶠ s in 𝓝 0, ∃ x' ∈ O, w165337 D (γ s) x x' ∧ D.co D.y₀ x' = c s := by
  obtain ⟨c1, c2, -⟩ := w667821 ch w109143 hx
  obtain ⟨Φ, p1, p2, w042049⟩ := v718188 ch w109143 w557745 c1 c2
  have d1 := (w797567 1 (E D x)).hasFDerivAt.comp_hasDerivAt 0 w113447
  have e1 : E D x = 1 * γ 0 * E D x := by rw [w586492, one_mul, one_mul]
  have t1 : Tendsto (fun s => 1 * γ s * E D x) (𝓝 0) (𝓝 (E D x)) :=
    d1.continuousAt.tendsto.mono_right (le_of_eq (congrArg 𝓝 e1.symm))
  refine ⟨fun s => Φ (1 * γ s * E D x : w427199 D.n ℂ), ?_, (p1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 e1).congr_deriv
    ((congrArg (fderiv ℂ Φ (E D x)) (congrArg (· * E D x) (one_mul (ad D.L ℂ Z)))).trans (p2 Z)),
    fun O hO => (t1.eventually (w042049 O hO)).mono fun s r => ?_⟩
  · obtain ⟨y', -, r1, r2⟩ := (w042049 _ univ_mem).self_of_nhds c1
    exact ((((w109143 D).2.2 _ w350410).2.2.2 _ _ c1 c2).1 _ r1 ▸ r2).trans (congrArg Φ e1)
  · obtain ⟨x', o, r1, r2⟩ := r (w165106 (w165106 N.w019269.w069774 (ga s)) c1)
    rw [one_mul] at r1
    exact ⟨x', o, (w112052 ch w109143 hx (ga s)).2 r1, r2⟩
theorem v089970 (hx : x ∈ D.X) (a : v298013 D G) (t : w165337 D G x y) : ∃ ψ : w295602 D.n ℂ → w295602 D.n ℂ, AnalyticAt ℂ ψ (D.co D.y₀ x) ∧
    (∀ O ∈ 𝓝[D.X] y, ∀ᶠ x' in 𝓝[D.X] x, ∃ y' ∈ O, w165337 D G x' y' ∧ D.co D.y₀ y' = ψ (D.co D.y₀ x')) ∧ ∀ Z,
      fderiv ℂ ψ (D.co D.y₀ x) (V D Z (D.co D.y₀ x)) = V D (G *ᵥ Z) (D.co D.y₀ y) ∧
      fderiv ℂ (fun ξ => D.w825404 (G * D.e2 ξ) D.y₀) (D.co D.y₀ x) (V D Z (D.co D.y₀ x)) =
        (la D (G *ᵥ Z) (D.co D.y₀ y) - la D Z (D.co D.y₀ x)) * D.w825404 G x := by
  obtain ⟨Ψ, w087246, -, w358612⟩ := v718188 ch w109143 w557745 (w165106 a (w667821 ch w109143 hx).1) ((w112052 ch w109143 hx a).1 t)
  have w855738 : w508730 (w356276 (D.co D.y₀ x)) fun ξ => G * D.e2 ξ := (w508730.const _).mul (w863079.e2 (w402188.2 analyticAt_id))
  obtain ⟨ψ, w464246, mv⟩ : ∃ ψ : w295602 D.n ℂ → w295602 D.n ℂ, AnalyticAt ℂ ψ (D.co D.y₀ x) ∧
      ∀ O ∈ 𝓝[D.X] y, ∀ᶠ x' in 𝓝[D.X] x, ∃ y' ∈ O, w165337 D G x' y' ∧ D.co D.y₀ y' = ψ (D.co D.y₀ x') := by
    refine ⟨_, w087246.comp_of_eq w855738.w464246 rfl, fun O hO => ?_⟩
    filter_upwards [(w855738.w464246.continuousAt.tendsto.comp (w816566 ch hx)).eventually (w358612 O hO), self_mem_nhdsWithin] with x' q h
    exact (q (w165106 a (w667821 ch w109143 h).1)).imp fun y' r => ⟨r.1, (w112052 ch w109143 h a).2 r.2.1, r.2.2⟩
  refine ⟨ψ, w464246, mv, fun Z => ?_⟩
  obtain ⟨γ, w586492, ga, w113447⟩ := w482450 Z
  have u := mul_nonsing_inv _ a.1
  have w606692 : G * γ 0 * G⁻¹ = 1 := by rw [w586492, mul_one, u]
  have w362906 := fun s => w165106 (w165106 a (ga s)) (v449048 a u)
  have w726247 : HasDerivAt (F := N.w523590 D.n) (fun s => (G * γ s * G⁻¹ : w427199 D.n ℂ)) (ad D.L ℂ (G *ᵥ Z)) 0 :=
    ((w797567 G G⁻¹).hasFDerivAt.comp_hasDerivAt 0 w113447).congr_deriv
      (show G * ad D.L ℂ Z * G⁻¹ = _ by rw [a.2, mul_nonsing_inv_cancel_right _ _ a.1])
  obtain ⟨c, c0, cd, ce⟩ := v239065 ch w109143 w557745 w586492 ga w113447 hx
  obtain ⟨c', -, w576969, w889717⟩ := v239065 ch w109143 w557745 (γ := fun s => G * γ s * G⁻¹) w606692 w362906 w726247 t.1
  have m := ((w109143 D).2.2 _ hx).2.2.2
  have ev : ∀ᶠ s in 𝓝 0, ψ (c s) = c' s ∧
      D.w825404 (G * D.e2 (c s)) D.y₀ * D.w825404 (γ s) x = D.w825404 (G * γ s * G⁻¹) y * D.w825404 G x := by
    filter_upwards [ce _ (mv _ univ_mem), w889717 _ univ_mem] with s ⟨x', ⟨y', _, s1, s2⟩, w624511, w886459⟩ ⟨y'', _, w407511, w215507⟩
    have w550863 := ((m _ _ a t).2.1 _ _ (w362906 s)).1 w407511
    rw [nonsing_inv_mul_cancel_right _ _ a.1] at w550863
    rw [← w886459, ← s2, ← w215507, ← w896855, ← w984706 ch w109143 hx (ga s) w624511, ← w984706 ch w109143 hx a t, nonsing_inv_mul_cancel_right _ _ a.1,
      (m _ _ (w165106 a (ga s)) w550863).1 y' (((m _ _ (ga s) w624511).2.1 _ _ a).1 s1)]
    exact ⟨rfl, rfl⟩
  refine ⟨(w464246.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 cd c0).unique
    (w576969.congr_of_eventuallyEq (ev.mono fun _ h => h.1)), ?_⟩
  have := ((((w621604 w855738 D.y₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 cd c0).fun_mul
    (w873905 ch w109143 w586492 w113447 hx)).unique (((w873905 ch w109143 (γ := fun s => G * γ s * G⁻¹) w606692 w726247 t.1).mul_const
      (D.w825404 G x)).congr_of_eventuallyEq (ev.mono fun _ h => h.2)))
  simp only [Function.comp_apply, ← c0, ← w896855] at this
  rw [w586492, w827375 ch w109143 hx] at this
  linear_combination this

end w581521.w240050.w298079
