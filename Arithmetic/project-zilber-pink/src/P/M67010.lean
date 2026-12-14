import P.M58596
import P.M26085
import P.M45529
import P.M13423

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.Ab
open Matrix Complex Filter Topology w174642.B w581521.w964983 w581521.w964983.P
open w581521.v783488 (w122178)
variable {D : w063846} (c : w122178 D) (hc : Lie.w725101) (ce : Lie.w264051) {y : w295602 D.n ℝ} {g : w427199 D.n ℝ} {v : Fin c.N → ℂ}

theorem w232268 (h : y ∈ D.X) (x : w295602 D.n ℂ) : D.pm y *ᵥ D.pm y *ᵥ x = D.pm y *ᵥ x := v783488.w851393.w669798 (v783488.w851393.w736555 (v749107 h) x)
theorem w427751 (a : N.v298013 D g) (y : w295602 D.n ℝ) : g.map ofReal * D.w046811 y = D.w046811 (g *ᵥ y) * g.map ofReal := by
  have := congrArg ofRealHom.mapMatrix (a.2 y)
  rw [map_mul, map_mul] at this
  rw [w063846.w046811, w063846.w046811, L.w108612, L.w108612]
  exact this
theorem w556210 (a : N.v298013 D g) : N.v298013 D (g.map ofReal) :=
  ⟨(isUnit_iff_isUnit_det _).1 (((isUnit_iff_isUnit_det g).2 a.1).map ofRealHom.mapMatrix), fun x => by
    rw [v783488.w851393.w995578 x, mulVec_add, mulVec_smul, ← L.w801708, ← L.w801708, w945512, w945512, map_add, map_add, map_smul, map_smul,
      mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg₂ (· + I • ·) (w427751 a _) (w427751 a _)⟩
theorem w595873 (a : N.v298013 D g) (y : w295602 D.n ℝ) : g.map ofReal * D.pm y = D.pm (g *ᵥ y) * g.map ofReal := by
  simp only [w063846.pm, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, w427751 a, (SemiconjBy.pow_right (w427751 a y) 2).eq]
theorem v516853 (R : Type) [Field R] [CharZero R] {α : w427199 D.n ℚ} {γ δ : w473129 D.n} (e : w430843 δ * α = α * w430843 γ) :
    w656176 R δ * α.map (Rat.cast : ℚ → R) = α.map (Rat.cast : ℚ → R) * w656176 R γ := by
  have k : ∀ γ : w473129 D.n, (Rat.castHom R).mapMatrix (w430843 γ) = w656176 R γ := fun γ => Matrix.ext fun i j => Rat.cast_intCast _
  have := congrArg (Rat.castHom R).mapMatrix e
  rw [map_mul, map_mul, k, k] at this
  exact this

include hc ce
theorem v099498 (h : y ∈ D.X) : ∃ G : Matrix (Fin c.N) (Fin D.n) ℂ, G * (D.pm y * c.B) = 1 ∧ D.pm y * c.B * G = D.pm y := by
  obtain ⟨F, hF⟩ := (D.pm y * c.B).mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w e =>
    c.op.2.2.2.1 ((v783488.w851393.trans hc ce w350410 h (v783488.w505966.w085891 c w) ((mulVec_mulVec _ _ _).trans e)).trans (mulVec_zero _).symm))
  have e : ∀ w, F (D.pm y *ᵥ c.B *ᵥ w) = w := fun w => by rw [mulVec_mulVec]; exact LinearMap.congr_fun hF w
  refine ⟨LinearMap.toMatrix' F * D.pm y, ext_iff_mulVec.2 fun w => ?_, ext_iff_mulVec.2 fun x => ?_⟩
  · simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, w232268 h, e, one_mulVec]
  · obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (v783488.w851393.w783438 hc ce w350410 h).isUnit) x
    obtain ⟨w, a⟩ := v783488.w505966.v814383 c hc ce z
    have : D.pm y *ᵥ x = D.pm y *ᵥ c.B *ᵥ w := by
      rw [← hz]
      simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub, w232268 h, a, sub_self, add_zero]
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, this, e]

theorem lam (h : v ∈ c.Ω) (w : Fin c.N → ℂ) :
    D.pm (c.pt v) *ᵥ v337716 (fderiv ℝ c.pt v w) = I • D.pm (c.pt v) *ᵥ c.B *ᵥ w := by
  refine mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (w450018 (D := D))) (dotProduct_eq _ _ fun u => ?_)
  rw [dotProduct_comm, dotProduct_comm _ u, ← toBilin'_apply', ← toBilin'_apply']
  change v783488.w505966.v027078 D _ _ = v783488.w505966.v027078 D _ _
  rw [map_smul, v783488.w505966.w201046, v783488.w505966.w201046, v783488.w505966.v908891 c hc ce h (v783488.w851393.w366738 (v749107 (c.bij.1 v h).1) u), smul_eq_mul]

theorem w107538 (a : w379299 D g) (h : v ∈ c.Ω) {G : Matrix (Fin c.N) (Fin D.n) ℂ} (e : G * (D.pm (g *ᵥ c.pt v) * c.B) = 1) :
    HasFDerivAt (fun v => c.cd (g *ᵥ c.pt v))
      (LinearMap.toContinuousLinearMap (G * (g.map ofReal * (D.pm (c.pt v) * c.B))).mulVecLin) v := by
  obtain ⟨F, -, hF⟩ := v783488.w309628.left c
  have m := fun x (hx : x ∈ c.Ω) => a.2 _ (c.bij.1 x hx).1
  have o := c.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.w464246.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v ((v783488.w690583.v957874 (F.restrictScalars ℝ) _).comp
      (v783488.w690583.w360852 hc ce w350410 (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, w066881, -⟩ := c.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c.pt v)) v
    (c.w464246.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c.bij.2 _ (m x hx)).2.1))
  refine hasFDerivAt_of_restrictScalars ℝ d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)
  have e2 : fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
    congrArg (· w) e1
  have l := lam c hc ce m1 (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w)
  rw [e2, w066881, L.w801708, mulVec_mulVec, ← w595873 a.1, ← mulVec_mulVec, lam c hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]

theorem w301269 (a : w379299 D g) : DifferentiableOn ℂ (fun v => c.cd (g *ᵥ c.pt v)) c.Ω := fun v h =>
  let ⟨_, e, _⟩ := v099498 c hc ce (a.2 _ (c.bij.1 v h).1)
  (w107538 c hc ce a h e).differentiableAt.differentiableWithinAt

include c in
theorem w342029 (h : w379299 D g) {f : w295602 D.n ℝ → ℂ} (m : f ∈ D.w414667) : (fun y => f (g *ᵥ y)) ∈ D.w414667 := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (w573381 : v ∈ c.Ω) => c.bij.2 _ (h.2 _ (c.bij.1 v w573381).1)
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(w733708 c).2 ((((w733708 c).1 a).comp (w301269 c hc ce h) fun v w573381 => (mm v w573381).1).congr
    fun v w573381 => congrArg f (mm v w573381).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (h.2 y hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

theorem v276258 (cn : w731612) (w130284 : v783488.w832119) (w457948 : v783488.v824674) (cm : w294633) : SL := fun D α h => by
  have a : w379299 D (w343542 α) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.w984431 h).1.1),
    L.w381899 h.2.2⟩, h.2.2.2⟩
  have q : (w343542 α).map ofReal = α.map (Rat.cast : ℚ → ℂ) := Matrix.ext fun i j => ofReal_ratCast _
  have u := w556210 a.1
  have z := fun y hy => (cn D).1 _ u y hy _ (((cn D).2.1 _ a).2 y hy)
  rw [q] at u z
  refine ⟨fun M p => ?_, fun c y hy => ⟨(z y hy).1, AnalyticAt.pi fun p => ?_, fun e => ?_⟩⟩
  · obtain ⟨c, -⟩ := w130284 D
    obtain ⟨M', p', -, b⟩ := (cm D D α h).2 M p
    refine ⟨M', p', fun k f m => ⟨w887782 (w342029 c hc ce a ((w902096 D).mul_mem m.1 ((w902096 D).pow_mem
      (w006277 cn (α.map (Rat.cast : ℚ → ℂ))⁻¹) k))) fun y hy => ?_, fun γ i y hy => ?_⟩⟩
    · have e := (z y hy).2.1 (α.map (Rat.cast : ℚ → ℂ))⁻¹
      rw [nonsing_inv_mul _ u.1, w827375 cn hy] at e
      beta_reduce
      rw [div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl
    · obtain ⟨δ, i', e⟩ := b γ i
      have e1 := (z y hy).2.1 (v930430 D δ)
      have e2 : w343542 α *ᵥ v089970 γ y = v089970 δ (w343542 α *ᵥ y) :=
        (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) (v516853 ℝ e).symm).trans (mulVec_mulVec _ _ _).symm)
      rw [show v930430 D δ * _ = _ * v930430 D γ from v516853 ℂ e, (w733844 cn (v783488.w851393.w206181 i) hy).2.1] at e1
      beta_reduce
      rw [e2, m.2 δ i' _ (a.2 y hy), ← v930430, ← v930430, ← mul_div_assoc, div_eq_div_iff
        (pow_ne_zero _ (z _ (w893910 (v783488.w851393.w206181 i) hy)).1) (pow_ne_zero _ (z y hy).1), mul_right_comm, ← mul_pow, ← e1,
        mul_pow]
      ring
  · obtain ⟨-, -, -, -, m⟩ := w457948 D c
    exact (m fun y => c.cd (w343542 α *ᵥ y) p).1 ((w733708 c).2 (differentiableOn_pi.1 (w301269 c hc ce a) p)) _ (c.bij.2 y hy).1
  · obtain ⟨m1, w066881, -⟩ := c.bij.2 y hy
    obtain ⟨G, g1, g2⟩ := v099498 c hc ce hy
    rw [(w107538 c hc ce a m1 (G := G) (by rw [w066881, e, g1])).fderiv, w066881, q]
    exact Eq.trans (b := (G * (α.map (Rat.cast : ℚ → ℂ) * (D.pm y * c.B))).trace)
      (Finset.sum_congr rfl fun p _ => congrFun (mulVec_single_one _ p) p)
      ((trace_mul_comm _ _).trans (by rw [Matrix.mul_assoc, g2]))

end w581521.w234091.Ab
