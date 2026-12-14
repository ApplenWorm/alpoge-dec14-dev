import P.M57200
import P.M69060

set_option autoImplicit false
noncomputable section
namespace w581521.v783488.w690583
open Matrix Complex Filter Topology w174642.B w581521.v783488.w851393 w228282.w468798

section
variable {𝕜 E A : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedField A]
  [NormedAlgebra 𝕜 A] {x : E}
  {κ : Type} [Fintype κ] [DecidableEq κ] {F G : E → Matrix κ κ A}
variable (𝕜) in
def w841018 (F : E → Matrix κ κ A) (x : E) : Prop := ∀ i j, AnalyticAt 𝕜 (fun w => F w i j) x
section
omit [DecidableEq κ]
lemma w841018.mul (a : w841018 𝕜 F x) (b : w841018 𝕜 G x) : w841018 𝕜 (fun w => F w * G w) x := fun i j =>
  Finset.analyticAt_fun_sum _ fun k _ => (a i k).mul (b k j)
lemma w841018.v481252 (a : w841018 𝕜 F x) {v : E → κ → A} (b : AnalyticAt 𝕜 v x) : AnalyticAt 𝕜 (fun w => F w *ᵥ v w) x :=
  AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun k _ =>
    (a i k).mul ((analyticAt_pi_iff (f := fun k w => v w k)).1 b k)
omit [Fintype κ]
lemma w841018.const (M : Matrix κ κ A) : w841018 𝕜 (fun _ : E => M) x := fun _ _ => analyticAt_const
lemma w841018.add (a : w841018 𝕜 F x) (b : w841018 𝕜 G x) : w841018 𝕜 (fun w => F w + G w) x := fun i j => (a i j).add (b i j)
lemma w841018.v121055 (a : w841018 𝕜 F x) (b : w841018 𝕜 G x) : w841018 𝕜 (fun w => F w - G w) x := fun i j => (a i j).sub (b i j)
lemma w841018.v480196 (a : w841018 𝕜 F x) : w841018 𝕜 (fun w => -F w) x := fun i j => (a i j).neg
lemma w841018.smul (a : w841018 𝕜 F x) (s : A) : w841018 𝕜 (fun w => s • F w) x := fun i j => analyticAt_const.mul (a i j)
end
lemma w841018.v728589 (a : w841018 𝕜 F x) : w841018 𝕜 (fun w => F w ^ 2) x := by simp only [pow_two]; exact a.mul a
lemma w841018.det (a : w841018 𝕜 F x) : AnalyticAt 𝕜 (fun w => (F w).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => a _ _)
lemma w841018.v308409 (a : w841018 𝕜 F x) (d : (F x).det ≠ 0) : w841018 𝕜 (fun w => (F w)⁻¹) x := fun i j => by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', adjugate_apply]
  refine (a.det.inv d).mul (w841018.det (F := fun w => (F w).updateRow j (Pi.single i 1)) fun p q => ?_)
  rcases eq_or_ne p j with rfl | e
  · simp only [updateRow_self]; exact analyticAt_const
  · simp only [updateRow_ne e]; exact a p q
lemma w841018.ad {n : ℕ} (L : w148367 n) {v : E → Fin n → A} (b : AnalyticAt 𝕜 v x) : w841018 𝕜 (fun w => ad L A (v w)) x := fun i j => by
  simp only [w581521.ad, Matrix.sum_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => ((analyticAt_pi_iff (f := fun k w => v w k)).1 b k).mul analyticAt_const
end

lemma v957874 {𝕜 E F : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →ₗ[𝕜] F) (x : E) : AnalyticAt 𝕜 f x :=
  (LinearMap.toContinuousLinearMap f).analyticAt x

lemma w873203 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {φ : E → F} {v : E}
    (d : DifferentiableAt ℝ φ v) (h : ∀ w, fderiv ℝ φ v (I • w) = I • fderiv ℝ φ v w) : DifferentiableAt ℂ φ v := by
  have k : ∀ (s : ℂ) w, fderiv ℝ φ v (s • w) = s • fderiv ℝ φ v w := fun s w => by
    rw [← re_add_im s]
    simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul, h]
  exact (differentiableAt_iff_restrictScalars ℝ d).2 ⟨{ fderiv ℝ φ v with map_smul' := k }, rfl⟩

lemma w868140 {n : ℕ} {L : w148367 n} {J : w295602 n ℝ} (w513829 : J ∈ w715738 L) : 0 ∈ Lie.v142819 L J :=
  ⟨zero_mem _, by rw [w945512, map_zero, zero_pow two_ne_zero, sub_zero, mul_one]; exact w513829.2⟩

lemma w264512 {n : ℕ} {L : w148367 n} {J b₀ : w295602 n ℝ} (w513829 : J ∈ w715738 L) (h : b₀ ∈ Lie.v142819 L J) :
    ∀ᶠ b in 𝓝 b₀, b ∈ Lie.pp L J → b ∈ Lie.v142819 L J := by
  have cS : Continuous fun b => Lie.w814766 L J * (1 - ad L ℝ b ^ 2) := continuous_matrix fun i j =>
    continuous_iff_continuousAt.2 fun v =>
      ((w841018.const _).mul ((w841018.const 1).v121055 (w841018.ad (𝕜 := ℝ) L analyticAt_id).v728589) i j).continuousAt
  refine (w174642.w787126.v439092 (X := w295602 n ℝ) (V := w295602 n ℝ) (E := {q | q.2 ⬝ᵥ (Lie.w814766 L J * (1 - ad L ℝ q.1 ^ 2)) *ᵥ q.2 ≤ 0})
    (isClosed_le (continuous_snd.dotProduct ((cS.comp continuous_fst).matrix_mulVec continuous_snd)) continuous_const)
    (fun x v s h => ?_) (x₀ := b₀) fun u k => by_contra fun u0 => (h.2.dotProduct_mulVec_pos u0).not_ge k).mono
      fun x hx m => ⟨m, .of_dotProduct_mulVec_pos ?_ fun u u0 => not_le.1 fun k => u0 (hx u k)⟩
  · change (s • v) ⬝ᵥ _ *ᵥ (s • v) ≤ 0
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h
  · change (Lie.w814766 L J * (1 - ad L ℝ x ^ 2))ᵀ = _
    rw [transpose_mul, show (Lie.w814766 L J)ᵀ = Lie.w814766 L J from w513829.2.1, transpose_sub, transpose_one, pow_two,
      transpose_mul, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, sym w513829 m, ← mul_assoc, sym w513829 m, mul_assoc]

variable {D : w063846} (hc : Lie.w725101) (ce : Lie.w264051)
include hc ce

theorem w360852 {y₁ y : w295602 D.n ℝ} (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : AnalyticAt ℝ (D.co y₁) y := by
  have a : w841018 ℝ D.w046811 y := .ad D.L (v957874 (w228811 D.n) y)
  have p : w841018 ℝ D.pm y := ((a.smul I).v121055 a.v728589).smul _
  exact ((((p.mul (.const _)).add (((w841018.const 1).v121055 p).mul (.const _))).v308409 (w783438 hc ce h₁ h)).v481252
    (p.v481252 analyticAt_const)).const_smul (c := I)

theorem w301269 {N : ℕ} (B : Matrix (Fin D.n) (Fin N) ℂ) {pt : (Fin N → ℂ) → w295602 D.n ℝ} {v : Fin N → ℂ}
    (d : DifferentiableAt ℝ pt v) (h : ∀ᶠ x in 𝓝 v, pt x ∈ D.X ∧ D.co D.y₀ (pt x) = B *ᵥ x) {z : w295602 D.n ℂ}
    (hz : z = v337716 D.y₀ + I • B *ᵥ v) (w : Fin N → ℂ) :
    ad D.L ℂ z *ᵥ v337716 (fderiv ℝ pt v w) + I • ad D.L ℂ (B *ᵥ w) *ᵥ v337716 (pt v) =
      I • (v337716 (fderiv ℝ pt v w) - I • B *ᵥ w) := by
  have mv : ∀ (M : w427199 D.n ℂ) {y : ℝ → w295602 D.n ℂ} {y'}, HasDerivAt y y' 0 → HasDerivAt (fun t => M *ᵥ y t) (M *ᵥ y') 0 :=
    fun M _ _ h => ((LinearMap.toContinuousLinearMap M.mulVecLin).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have l : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have y : HasDerivAt (fun t : ℝ => v337716 (pt (v + t • w))) (v337716 (fderiv ℝ pt v w)) 0 :=
    (LinearMap.toContinuousLinearMap (w228811 D.n)).hasFDerivAt.comp_hasDerivAt 0
      (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp))
  have a := (mv (ad D.L ℂ z) y).fun_add ((hasDerivAt_id' (0 : ℝ)).fun_smul ((mv (ad D.L ℂ (B *ᵥ w)) y).fun_const_smul I))
  have b := (y.fun_sub (((hasDerivAt_id' (0 : ℝ)).smul_const (I • B *ᵥ w)).const_add z)).fun_const_smul I
  have := a.unique (b.congr_of_eventuallyEq ?_)
  · simpa only [zero_smul, zero_add, add_zero, one_smul] using this
  filter_upwards [(show Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) by simpa using l.continuousAt.tendsto).eventually h]
    with t ⟨h1, h2⟩
  have r := (rel hc ce w347119 h1).2
  have s : D.w046811 (pt (v + t • w)) *ᵥ v337716 (pt (v + t • w)) = 0 := by
    have := w605519 (L := D.L) (v337716 (pt (v + t • w))) (v337716 (pt (v + t • w)))
    change ad D.L ℂ _ *ᵥ _ = 0
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this
  rw [h2, mulVec_add, mulVec_smul, smul_add, ← add_assoc, ← hz, smul_comm I t] at r
  rw [← r, mulVec_sub, s, zero_sub, mulVec_add, mulVec_smul, mulVec_smul, w605519 z, w605519 (B *ᵥ w), neg_add, smul_neg,
    smul_neg]
  rfl

theorem v054026 {N : ℕ} (B : Matrix (Fin D.n) (Fin N) ℂ) {pt : (Fin N → ℂ) → w295602 D.n ℝ} {v : Fin N → ℂ}
    (d : DifferentiableAt ℝ pt v) (h : ∀ᶠ x in 𝓝 v, pt x ∈ D.X ∧ D.co D.y₀ (pt x) = B *ᵥ x) (w : Fin N → ℂ) :
    fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w) := by
  obtain ⟨z, hz⟩ : ∃ z, z = v337716 D.y₀ + I • B *ᵥ v := ⟨_, rfl⟩
  have k := w301269 hc ce B d h hz
  obtain ⟨h1, h2⟩ := h.self_of_nhds
  have r := (rel hc ce w347119 h1).2
  rw [h2, ← hz] at r
  have a := k w
  have b := k (I • w)
  rw [mulVec_smul, w945512 (I • _), map_smul (w447472 D.L ℂ), smul_mulVec, ← w945512] at b
  have e := (w368919 (L := D.L) (J := -pt v) (ξ := v337716 (fderiv ℝ pt v w) + I • v337716 (fderiv ℝ pt v (I • w))) (by
    rw [w902882 (-_), map_neg, w945512, map_neg, neg_mulVec, neg_smul, neg_inj]
    refine w456038 (E := (D.w046811 (pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (w778835 (w959996 h1)) (shift r) ?_
    rw [mulVecLin_apply, mulVecLin_apply, w945512 (_ - z), map_sub, sub_mulVec, ← w945512 z, mulVec_add (ad D.L ℂ z),
      mulVec_smul (ad D.L ℂ z)]
    refine congrArg (HSub.hSub (D.w046811 (pt v) *ᵥ _)) ?_
    linear_combination (norm := module) -a - I • b +
      I_mul_I • (I • ad D.L ℂ (B *ᵥ w) *ᵥ v337716 (pt v) + (I * I) • B *ᵥ w))).2
  have := congrArg (w936059 D.n) e
  rw [w419120, Lie.w596062, w168872, w168872, Lie.w059037, w945512, map_neg, neg_mulVec] at this
  exact this.symm

theorem ex (w088230 : w005369) (D : w063846) : Nonempty (w122178 D) := by
  obtain ⟨bij, w321856, w236842, -⟩ := hc _ D.L D.y₀ D.mem
  let V := LinearMap.range (D.pm D.y₀).mulVecLin
  let b := Module.finBasis ℂ V
  let T := V.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have inj : Function.Injective T := Subtype.val_injective.comp b.equivFun.symm.injective
  obtain ⟨F, hF⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have w747705 : ∀ v, F (T v) = v := LinearMap.congr_fun hF
  have w510360 : ∀ v, D.w046811 D.y₀ *ᵥ T v = -I • T v := fun v => by
    obtain ⟨x, e⟩ := (b.equivFun.symm v).2
    rw [show T v = D.pm D.y₀ *ᵥ x from e.symm]
    exact w736555 D.mem x
  have w205635 : ∀ ξ, D.w046811 D.y₀ *ᵥ ξ = -I • ξ → T (F ξ) = ξ := fun ξ e => by
    have : T (b.equivFun ⟨ξ, ξ, w669798 e⟩) = ξ := by simp [T]
    rw [← this, w747705]
  have w039685 := LinearMap.toMatrix'_mulVec T
  let R := w567187 D.n ∘ₗ T.restrictScalars ℝ
  let pt := fun v => Lie.w389865 D.L D.y₀ (R v)
  let cd := fun y => F (D.co D.y₀ y)
  have p1 : ∀ v ∈ R ⁻¹' Lie.v142819 D.L D.y₀, pt v ∈ D.X ∧ D.co D.y₀ (pt v) = T v := fun v h =>
    ⟨bij.mapsTo h, ((ce D _ w347119).2.2 _ h).1.trans (w368919 (w510360 v)).2⟩
  have p2 : ∀ y ∈ D.X, cd y ∈ R ⁻¹' Lie.v142819 D.L D.y₀ ∧ pt (cd y) = y := fun y h => by
    obtain ⟨a, ha, e1, e2⟩ := v477196 hc ce w347119 h
    have : R (cd y) = a := by
      change w567187 _ (T (F _)) = a
      rw [w205635 _ (rel hc ce w347119 h).1, e2, Lie.w596062, w419120]
    exact ⟨show R (cd y) ∈ _ from this ▸ ha, (congrArg _ this).trans e1.symm⟩
  have w042049 : ∀ v ∈ R ⁻¹' Lie.v142819 D.L D.y₀, cd (pt v) = v := fun v h => (congrArg F (p1 v h).2).trans (w747705 v)
  have w604354 : ∀ v, w841018 ℝ (fun v => ad D.L ℝ (R v)) v := fun v => .ad D.L (v957874 R v)
  have op : IsOpen (R ⁻¹' Lie.v142819 D.L D.y₀) := isOpen_iff_mem_nhds.2 fun v h =>
    ((v957874 R v).continuousAt.eventually (w264512 D.mem h)).mono fun x hx => hx (w368919 (w510360 x)).1
  have a1 : AnalyticOnNhd ℝ pt (R ⁻¹' Lie.v142819 D.L D.y₀) := fun v h =>
    ((((w841018.const 1).v121055 (w604354 v)).v308409 (v791575 h)).mul ((w841018.const 1).add (w604354 v))).v481252 analyticAt_const
  have a2 : ∀ y ∈ D.X, AnalyticAt ℝ cd y := fun y h => (v957874 (F.restrictScalars ℝ) _).comp (w360852 hc ce w347119 h)
  have c : ∀ v ∈ R ⁻¹' Lie.v142819 D.L D.y₀, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w) := fun v h =>
    v054026 hc ce (LinearMap.toMatrix' T) (a1 v h).differentiableAt
      (mem_of_superset (op.mem_nhds h) fun x hx => ⟨(p1 x hx).1, (p1 x hx).2.trans (w039685 x).symm⟩)
  refine ⟨⟨_, LinearMap.toMatrix' T, R ⁻¹' Lie.v142819 D.L D.y₀, pt, cd, ⟨op, w321856.linear_preimage R, ?_,
    fun v w e => inj (by rwa [w039685, w039685] at e), ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, w039685, w669798 (w510360 v)]⟩,
    ⟨fun v h => ⟨(p1 v h).1, w042049 v h⟩, fun y h => ⟨(p2 y h).1, (p2 y h).2, (w039685 _).trans (w205635 _ (rel hc ce w347119 h).1)⟩⟩,
    ⟨a1, fun y h => (a2 y h).continuousAt.continuousWithinAt⟩, c, fun γ hγ => ?_⟩⟩
  · obtain ⟨K, -, hK⟩ := R.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 fun v w e => inj (by
      rw [← (w368919 (w510360 v)).2, ← (w368919 (w510360 w)).2]
      exact congrArg _ e))
    exact hK.isBounded_preimage w236842
  let g := LinearMap.toContinuousLinearMap (w656176 ℝ γ).mulVecLin
  have d : DifferentiableOn ℂ (fun v => cd (v089970 γ (pt v))) (R ⁻¹' Lie.v142819 D.L D.y₀) := fun v h => by
    have m := w893910 hγ (p1 v h).1
    obtain ⟨m1, w066881⟩ := p2 _ m
    have d1 := g.hasFDerivAt.comp v (a1 v h).differentiableAt.hasFDerivAt
    have d2 : DifferentiableAt ℝ (fun v => cd (v089970 γ (pt v))) v :=
      DifferentiableAt.comp (g := cd) (f := g ∘ pt) v (a2 _ m).differentiableAt d1.differentiableAt
    have d3 := (a1 _ m1).differentiableAt.hasFDerivAt
    have e1 := (HasFDerivAt.comp (g := pt) (f := fun v => cd (v089970 γ (pt v))) v d3 d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq
      (mem_of_superset (op.mem_nhds h) fun x hx => (p2 _ (w893910 hγ (p1 x hx).1)).2))
    have e2 := (HasFDerivAt.comp (g := cd) (f := pt) _ (a2 _ (p1 _ m1).1).differentiableAt.hasFDerivAt d3).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (mem_of_superset (op.mem_nhds m1) w042049))
    have w694113 : ∀ w, fderiv ℝ pt (cd (v089970 γ (pt v))) (fderiv ℝ (fun v => cd (v089970 γ (pt v))) v w) =
        w656176 ℝ γ *ᵥ fderiv ℝ pt v w := fun w => congrArg (· w) e1
    refine (w873203 d2 fun w => Function.LeftInverse.injective (f := fderiv ℝ pt (cd (v089970 γ (pt v))))
      (g := fderiv ℝ cd (pt (cd (v089970 γ (pt v))))) (fun w => congrArg (· w) e2) ?_).differentiableWithinAt
    rw [w694113, c v h, c _ m1, w694113, w066881, mulVec_neg, mulVec_mulVec, mulVec_mulVec, w787498 hγ]
    rfl
  exact fun v h => AnalyticAt.pi fun p => w088230 _ _ _ op (differentiableOn_pi.1 d p) v h

theorem w589918 (w088230 : w005369) : w832119 := fun D => by
  obtain ⟨c⟩ := ex hc ce w088230 D
  let P := MvPolynomial (Fin c.N) ℂ
  let Z : w295602 D.n P := c.B.map MvPolynomial.C *ᵥ MvPolynomial.X
  let e : w295602 D.n P → w427199 D.n P := fun Z => 1 + ad D.L P Z + (MvPolynomial.C (2 : ℂ)⁻¹ : P) • ad D.L P Z ^ 2
  have he : ∀ v Z, (MvPolynomial.eval v).mapMatrix (e Z) = D.e2 fun i => MvPolynomial.eval v (Z i) := fun v Z => by
    have a : (MvPolynomial.eval v).mapMatrix (ad D.L P Z) = ad D.L ℂ fun i => MvPolynomial.eval v (Z i) := by
      ext p q; simp [ad, Matrix.sum_apply]
    rw [map_add, map_add, map_one, w063846.e2, ← a, ← map_pow]
    generalize ad D.L P Z ^ 2 = Q
    exact congrArg _ (Matrix.ext fun p q => (map_mul (MvPolynomial.eval v) _ (Q p q)).trans
      (congrArg (· * MvPolynomial.eval v (Q p q)) (MvPolynomial.eval_C _)))
  have w512847 : ∀ v i, MvPolynomial.eval v (Z i) = (c.B *ᵥ v) i := fun v i => by simp [Z, mulVec, dotProduct]
  have e1 : ∀ v, (MvPolynomial.eval v).mapMatrix (e Z) = D.e2 (c.B *ᵥ v) := fun v =>
    (he v Z).trans (congrArg _ (funext (w512847 v)))
  have e2 : ∀ v, (MvPolynomial.eval v).mapMatrix (e (-Z)) = D.e2 (-(c.B *ᵥ v)) := fun v =>
    (he v _).trans (congrArg _ (funext fun i => (map_neg _ _).trans (congrArg _ (w512847 v i))))
  refine ⟨c, fun M => ⟨fun γ v => c.cd (v089970 γ.1 (c.pt v)), (Units.coeHom _).comp (D.w499190 M).subtype, e Z, e (-Z),
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun v => ⟨e1 v, e2 v⟩⟩, fun v h => ⟨?_, fun γ => ?_⟩,
    Matrix.ext fun p q => MvPolynomial.funext fun v => ?_, w078241 D.mem⟩⟩
  · exact (congrArg c.cd (congrFun w174642.w213904.v834731 _)).trans (c.bij.1 v h).2
  · have m := c.bij.2 _ (w893910 (w206181 γ.2) (c.bij.1 v h).1)
    refine ⟨m.1, c.w499379 _ (w206181 γ.2) v h, fun δ => ?_⟩
    beta_reduce
    rw [m.2.1]
    exact congrArg c.cd (congrFun (w174642.w213904.w963817 _ _) _)
  · have : (MvPolynomial.eval v).mapMatrix (e (-Z) * e Z) = (MvPolynomial.eval v).mapMatrix 1 := by
      rw [map_mul, e1, e2, map_one]
      exact w116488 D.mem (by rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact w736555 D.mem _)
    exact congrFun (congrFun this p) q

end w581521.v783488.w690583
