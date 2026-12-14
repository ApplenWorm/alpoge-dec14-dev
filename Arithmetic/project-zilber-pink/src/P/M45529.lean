import P.M62955

set_option autoImplicit false
noncomputable section
namespace w581521.v783488.w505966
open Matrix Complex Filter Topology w174642.B w581521.v783488.w851393 w581521.v783488.w690583 w581521.v783488.w309628

section
variable {N : ℕ}
def w683382 (a : ℂ) (r : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of (Fin.cons (Fin.cons a r) fun p => Fin.cons 0 (M p))
lemma w686464 (a : ℂ) (r : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : (w683382 a r M).det = a * M.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun p _ => by
    rw [show w683382 a r M p.succ 0 = 0 from rfl, mul_zero, zero_mul], add_zero]
  exact congrArg (· * M.det) (one_mul a)
def v778588 (x : Fin (N + 1) → ℂ) (l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of fun i => Fin.cons (x i) fun p => l i (Pi.single p 1)
lemma w869811 (x : Fin (N + 1) → ℂ) (l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ) (a : ℂ) (r : Fin N → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    v778588 x l * w683382 a r M = of fun i => Fin.cons (x i * a) fun q => x i * r q + l i (M *ᵥ Pi.single q 1) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ((congrArg _ (Finset.sum_eq_zero fun p _ => mul_zero _)).trans (add_zero _))
    (fun q => congrArg (x i * r q + ·) ?_) j
  rw [pi_eq_sum_univ' (M *ᵥ Pi.single q 1), map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, mulVec_single_one]
  exact mul_comm _ _
lemma w276288 {x x' : Fin (N + 1) → ℂ} {l l' : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ} {s : ℂ} {μ : (Fin N → ℂ) → ℂ}
    {M : Matrix (Fin N) (Fin N) ℂ} (a : ∀ i, x' i = s * x i) (b : ∀ i w, l' i (M *ᵥ w) = s * l i w + x i * μ w) :
    (v778588 x' l').det * M.det = s ^ (N + 1) * (v778588 x l).det := by
  have : v778588 x' l' * w683382 1 0 M = v778588 x l * w683382 s (fun q => μ (Pi.single q 1)) (s • 1) := by
    rw [w869811, w869811]
    refine congrArg of (funext fun i => congrArg₂ _ (by rw [a, mul_one, mul_comm]) (funext fun q => ?_))
    rw [b, smul_mulVec, one_mulVec, map_smul, Pi.zero_apply, mul_zero, zero_add, add_comm, smul_eq_mul]
  have := congrArg det this
  rw [det_mul, det_mul, w686464, w686464, one_mul, det_smul, det_one, mul_one, Fintype.card_fin] at this
  rw [this]; ring
end

variable {D : w063846}
variable (D) in
def v027078 : w295602 D.n ℂ →ₗ[ℂ] w295602 D.n ℂ →ₗ[ℂ] ℂ := toBilin' (w825663 D.L ℂ)
lemma w156724 (S T : w427199 D.n ℂ) (x y : w295602 D.n ℂ) : v027078 D (S *ᵥ x) (T *ᵥ y) = x ⬝ᵥ (Sᵀ * w825663 D.L ℂ * T) *ᵥ y := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  exact toBilin'_apply' _ _ _
lemma w494863 (a x y : w295602 D.n ℂ) : v027078 D x (ad D.L ℂ a *ᵥ y) = -v027078 D (ad D.L ℂ a *ᵥ x) y := by
  have e := w156724 1 (ad D.L ℂ a) x y
  have e' := w156724 (ad D.L ℂ a) 1 x y
  rw [one_mulVec] at e e'
  rw [e, e', transpose_one, one_mul, mul_one, eq_neg_of_add_eq_zero_left (w650301 a), neg_mulVec, dotProduct_neg, neg_neg]
lemma w201046 (y : w295602 D.n ℝ) (x x' : w295602 D.n ℂ) : v027078 D x (D.pm y *ᵥ x') = v027078 D (D.v132842 y *ᵥ x) x' := by
  simp only [w243478, w843047, w063846.w046811, map_smul, map_sub, map_add, map_neg, w494863, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.neg_apply, smul_eq_mul]
  ring
lemma w476037 (γ : w473129 D.n) (y : w295602 D.n ℝ) : v337716 (w656176 ℝ γ *ᵥ y) = w656176 ℂ γ *ᵥ v337716 y := funext fun i => by
  simp [v337716, mulVec, dotProduct]
lemma w887782 {f f' : w295602 D.n ℝ → ℂ} (h : f ∈ D.w414667) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.w414667 :=
  let ⟨⟨φ, a, b⟩, C, k, d⟩ := h
  ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ d y hy⟩

variable (c : w122178 D) (hc : Lie.w725101) (ce : Lie.w264051)
lemma w085891 (w : Fin c.N → ℂ) : D.w046811 D.y₀ *ᵥ c.B *ᵥ w = -I • c.B *ᵥ w := by
  rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact w736555 D.mem _
include hc ce

lemma v814383 (x : w295602 D.n ℂ) : ∃ w, c.B *ᵥ w = D.pm D.y₀ *ᵥ x := by
  have e := w736555 D.mem x
  generalize D.pm D.y₀ *ᵥ x = ξ at *
  obtain ⟨t, t0, h⟩ := ((show Tendsto (fun t : ℝ => t • w567187 _ ξ) (𝓝 0) (𝓝 0) from
    Continuous.tendsto' (by fun_prop) _ _ (zero_smul _ _)).eventually (w264512 D.mem (w868140 D.mem))).exists_gt
  have h := h (Submodule.smul_mem _ _ (w368919 e).1)
  have := (c.bij.2 _ ((hc _ D.L D.y₀ D.mem).1.mapsTo h)).2.2.trans ((ce D _ w347119).2.2 _ h).1
  rw [← map_smul, (w368919 (L := D.L) (J := D.y₀) (ξ := t • ξ) (by
    rw [mulVec_smul, show ad D.L ℂ (v337716 D.y₀) *ᵥ ξ = _ from e, smul_comm])).2] at this
  exact ⟨t⁻¹ • _, by rw [mulVec_smul, this, inv_smul_smul₀ t0.ne']⟩

variable {v : Fin c.N → ℂ} (h : v ∈ c.Ω)
include h
lemma v908891 {u : w295602 D.n ℂ} (e : D.w046811 (c.pt v) *ᵥ u = I • u) (w : Fin c.N → ℂ) :
    v027078 D u (v337716 (fderiv ℝ c.pt v w)) = I * v027078 D u (c.B *ᵥ w) := by
  have k := congrArg (v027078 D u) (w301269 hc ce c.B (c.w464246.1 v h).differentiableAt
    ((c.op.1.eventually_mem h).mono fun x hx => ⟨(c.bij.1 x hx).1, w929001 c hx⟩) rfl w)
  have r := (rel hc ce w347119 (c.bij.1 v h).1).2
  rw [w929001 c h] at r
  have z : ad D.L ℂ _ *ᵥ u = 0 := w579066 (E := (D.w046811 (c.pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I
    (w778835 (w959996 (c.bij.1 v h).1)) (shift r) e
  have e : ad D.L ℂ (v337716 (c.pt v)) *ᵥ u = I • u := e
  rw [w945512, map_sub, sub_mulVec, ← w945512, ← w945512, e, sub_eq_zero] at z
  rw [w605519 (c.B *ᵥ w)] at k
  simp only [map_add, map_sub, map_neg, map_smul, w494863, ← z, e, LinearMap.smul_apply, smul_eq_mul] at k
  linear_combination (I / 2) * k + (v027078 D u (v337716 (fderiv ℝ c.pt v w)) - I * v027078 D u (c.B *ᵥ w)) * I_mul_I

lemma v761929 {η : w295602 D.n ℂ} (e : D.w046811 D.y₀ *ᵥ η = I • η) :
    D.w046811 (c.pt v) *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η = I • D.e2 (c.B *ᵥ v) *ᵥ η := by
  have r := (rel hc ce w347119 (c.bij.1 v h).1).2
  rw [w929001 c h] at r
  have s := shift (w085891 c v)
  have z : ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ η = 0 :=
    w850106 (E := (D.w046811 D.y₀).mulVecLin) (W := (ad D.L ℂ (c.B *ᵥ v)).mulVecLin) w096610 (w778835 D.mem) s η
  have e : ad D.L ℂ (v337716 D.y₀) *ᵥ η = I • η := e
  refine w456038 (E := (D.w046811 (c.pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (w778835 (w959996 (c.bij.1 v h).1))
    (shift r) ?_
  rw [mulVecLin_apply, mulVecLin_apply, w945512 (_ - _), map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec]
  refine congrArg (HSub.hSub (D.w046811 (c.pt v) *ᵥ _)) ?_
  simp only [← w945512, w063846.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add, mulVec_smul, s, e, z]
  module

theorem v511422 {γ : w473129 D.n} (g : w323984 D.L D.y₀ γ) : D.w825404 (w656176 ℂ γ) (c.pt v) *
    (LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (v089970 γ (c.pt v))) v).toLinearMap).det = 1 := by
  obtain ⟨m1, w066881, -⟩ := c.bij.2 _ (w893910 g (c.bij.1 v h).1)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (v089970 γ (c.pt v))) v
    (c.w464246.1 _ m1).differentiableAt.hasFDerivAt
    ((c.w499379 γ g v h).differentiableAt.hasFDerivAt.restrictScalars ℝ)).unique
      (((LinearMap.toContinuousLinearMap (w656176 ℝ γ).mulVecLin).hasFDerivAt.comp v
        (c.w464246.1 v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          ((c.op.1.eventually_mem h).mono fun x hx => (c.bij.2 _ (w893910 g (c.bij.1 x hx).1)).2.1))
  generalize hA : LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (v089970 γ (c.pt v))) v).toLinearMap = A
  have e2 : ∀ w, fderiv ℝ c.pt (c.cd (v089970 γ (c.pt v))) (A *ᵥ w) = w656176 ℝ γ *ᵥ fderiv ℝ c.pt v w := fun w => by
    rw [← hA, LinearMap.toMatrix'_mulVec]; exact congrArg (· w) e1
  have w694113 : ∀ η w, D.w046811 D.y₀ *ᵥ η = I • η →
      v027078 D (w656176 ℂ γ *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = v027078 D η (c.B *ᵥ w) := fun η w e => by
    have f := v761929 c hc ce h e
    have p := v908891 c hc ce m1 (u := w656176 ℂ γ *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (by
      rw [w066881, w063846.w046811, v089970, w476037, mulVec_mulVec, ← w787498 g, ← mulVec_mulVec, ← mulVec_smul]
      exact congrArg _ f) (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := w579066 (E := (D.w046811 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) w096610
      (w778835 D.mem) (shift (w085891 c v)) (w085891 c w)
    have z' : ∀ x, v027078 D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← w494863, z, map_zero]
    rw [e2, w476037, w156724, w924887 g, ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((v908891 c hc ce h f w).symm.trans p)]
    simp only [w063846.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨G, hG⟩ : ∃ G, G = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * G = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := v814383 c hc ce x
    rw [hG, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : G * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hG, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.v132842 D.y₀ * w656176 ℂ γ * D.e2 (c.B *ᵥ v) * D.v132842 D.y₀ + (1 - D.v132842 D.y₀))ᵀ * w825663 D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = w825663 D.L ℂ := w307637 fun u x => by
    have b : ∀ s w, v027078 D (D.v132842 D.y₀ *ᵥ s) (c.B *ᵥ w) = v027078 D s (c.B *ᵥ w) := fun s w => by
      rw [← w201046, w669798 (w085891 c w)]
    have a := w694113 _ (G *ᵥ x) (w366738 D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← w156724, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = v027078 D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, w201046, w617225 (w366738 D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [w063846.w825404, w929001 c h]
  exact mul_right_cancel₀ (w084195 D.mem) (this.trans (one_mul _).symm)

omit h c in
theorem w325679 (w457948 : v824674) : w580855 := fun D c M k f hf => by
  obtain ⟨𝓗, h1, h2, -, h3⟩ := w457948 D c
  have m : ∀ i, (fun v => f i (c.pt v)) ∈ 𝓗 := fun i =>
    (h1 _).2 (w887782 (hf i).1 fun y hy => congrArg (f i) (c.bij.2 y hy).2.1)
  have w464246 : ∀ i, AnalyticOnNhd ℂ (fun v => f i (c.pt v)) c.Ω := fun i => (h3 _).1 (hf i).1.1
  refine ⟨?_, fun γ hγ y hy => ?_⟩
  · let W : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) 𝓗 :=
      of fun i => Fin.cons ⟨_, m i⟩ fun p => ⟨_, h2 _ (m i) (Pi.single p 1)⟩
    refine w887782 ((h1 _).1 W.det.2) fun y hy => Eq.trans (congrArg det (Matrix.ext fun i j => ?_))
      (RingHom.map_det ((Pi.evalRingHom _ (c.cd y)).comp 𝓗.val.toRingHom) W).symm
    exact Fin.cases (congrArg (f i) (c.bij.2 y hy).2.1.symm) (fun _ => rfl) j
  have g := w206181 hγ
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  have w934057 : AnalyticAt ℂ (fun v => D.w825404 (w656176 ℂ γ) (c.pt v) ^ k) v := by
    have a : w841018 ℂ (fun v => ad D.L ℂ (c.B *ᵥ v)) v := .ad D.L (v957874 c.B.mulVecLin v)
    refine ((((((w841018.const (D.v132842 D.y₀ * w656176 ℂ γ)).mul (((w841018.const 1).add a).add (a.v728589.smul (2 : ℂ)⁻¹))).mul
      (.const (D.v132842 D.y₀))).add (.const (1 - D.v132842 D.y₀))).det.congr
        ((c.op.1.eventually_mem h).mono fun x hx => ?_)).pow k :)
    beta_reduce
    rw [w063846.w825404, w929001 c hx, w063846.e2]
  have e := w276288 (x := fun i => f i (c.pt v)) (x' := fun i => f i (v089970 γ (c.pt v)))
    (l := fun i => fderiv ℂ (fun v => f i (c.pt v)) v)
    (l' := fun i => fderiv ℂ (fun v => f i (c.pt v)) (c.cd (v089970 γ (c.pt v))))
    (μ := fderiv ℂ (fun v => D.w825404 (w656176 ℂ γ) (c.pt v) ^ k) v)
    (M := LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (v089970 γ (c.pt v))) v).toLinearMap)
    (fun i => (hf i).2 γ hγ _ hy) fun i w => by
      rw [LinearMap.toMatrix'_mulVec]
      exact congrArg (· w) ((HasFDerivAt.comp (g := fun v => f i (c.pt v)) (f := fun v => c.cd (v089970 γ (c.pt v))) v
        (w464246 i _ (c.bij.2 _ (w893910 g hy)).1).differentiableAt.hasFDerivAt
        (c.w499379 γ g v h).differentiableAt.hasFDerivAt).unique
          ((w934057.differentiableAt.hasFDerivAt.mul (w464246 i v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
            ((c.op.1.eventually_mem h).mono fun x hx => (congrArg (f i) (c.bij.2 _ (w893910 g (c.bij.1 x hx).1)).2.1).trans
              ((hf i).2 γ hγ _ (c.bij.1 x hx).1))))
  have j := v511422 c hc ce h g
  beta_reduce
  rw [(c.bij.1 v h).2, pow_succ', mul_comm (c.N + 1), pow_mul, mul_assoc]
  exact ((congrArg _ e.symm).trans ((mul_left_comm _ _ _).trans ((congrArg _ j).trans (mul_one _)))).symm

end w581521.v783488.w505966
