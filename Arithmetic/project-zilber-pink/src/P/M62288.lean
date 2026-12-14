import P.M23159
import P.M71544

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.v132643.G
open Matrix Complex Filter Topology w581521.w964983 w581521.w964983.P w581521.w234091.Ab
open w581521.v783488 (w122178)
open w581521.v783488.w505966 (w683382 w686464)
open w933418 (w940399 v159054 v083616)

def w396367 {a b : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin a) (Fin b) R) : R := if h : b = a then (M.submatrix (Fin.cast h) id).det else 0
theorem w567767 {a : ℕ} (M : w427199 a ℂ) : w396367 M = M.det := dif_pos rfl
theorem w788577 {a b c : ℕ} (h : a = b) (h' : b = c) (M : Matrix (Fin a) (Fin b) ℂ) (N : Matrix (Fin b) (Fin c) ℂ) :
    w396367 (M * N) = w396367 M * w396367 N := by subst h h'; simp only [w567767, det_mul]
theorem w234075 {a b : ℕ} (e : b + 1 = a + 1) (x : Fin (a + 1) → ℂ) (P : Fin (a + 1) → Fin b → ℂ) (M : Matrix (Fin b) (Fin a) ℂ) :
    (of fun i => Fin.cons (x i) (P i ᵥ* M) : w427199 (a + 1) ℂ).det =
      (of fun i => Fin.cons (x (Fin.cast e i)) (P (Fin.cast e i)) : w427199 (b + 1) ℂ).det * w396367 M := by
  obtain rfl := Nat.succ.inj e
  rw [w567767, ← one_mul M.det, ← w686464 1 0, ← det_mul]
  exact congrArg det (Matrix.ext fun i => Fin.cases (by simp [w683382, Matrix.mul_apply, Fin.sum_univ_succ]) fun p => by
    simp [w683382, Matrix.mul_apply, Fin.sum_univ_succ, vecMul, dotProduct])
theorem v115716 {a b : ℕ} {M : Matrix (Fin a) (Fin b) ℂ} {N : Matrix (Fin b) (Fin a) ℂ} (h : M * N = 1) : a ≤ b := by
  simpa [h] using (rank_mul_le_left M N).trans M.rank_le_width
variable {D D' E : w063846} (c : w122178 D) (c' : w122178 D') (hc : Lie.w725101) (ce : Lie.w264051) {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {y : w295602 D.n ℝ}
theorem w354353 (β : Matrix (Fin E.n) (Fin D'.n) ℚ) : v159054 (β * α) y = v159054 β (v159054 α y) :=
  (congrArg (· *ᵥ y) (L.w932100 β α)).trans (mulVec_mulVec _ _ _).symm
theorem w221738 : v159054 (D' := D) 1 y = y := (congrArg (· *ᵥ y) L.w261683).trans (one_mulVec y)
theorem w616951 : D.Hom D 1 := ⟨by simp, fun _ h => (w221738 (D := D)).symm.subst (motive := (· ∈ D.X)) h⟩
def w473444 (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : w295602 D.n ℝ) : Matrix (Fin c'.N) (Fin c.N) ℂ :=
  LinearMap.toMatrix' (fderiv ℂ (fun v => c'.cd (v159054 α (c.pt v))) (c.cd y)).toLinearMap
theorem w800632 (c₁ : w122178 D) {F : (Fin c.N → ℂ) →ₗ[ℂ] Fin c₁.N → ℂ} (e : ∀ v ∈ c.Ω, c₁.cd (c.pt v) = F v) (h : y ∈ D.X) :
    w473444 c c₁ 1 y = LinearMap.toMatrix' F := congrArg (fun A => LinearMap.toMatrix' A.toLinearMap) (F.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq
      ((c.op.1.eventually_mem (c.bij.2 y h).1).mono fun v m => (congrArg _ w221738).trans (e v m))).fderiv
theorem w538809 (h : y ∈ D.X) : w473444 c c 1 y = 1 := (w800632 c c (F := .id) (fun v m => (c.bij.1 v m).2) h).trans LinearMap.toMatrix'_id
theorem w725722 (c₁ : w122178 D) (h : y ∈ D.X) : w473444 c c₁ 1 y = w473444 c c₁ 1 D.y₀ := by
  obtain ⟨⟨F, -, f⟩, G, g, -⟩ := And.intro (v783488.w309628.left c₁) (v783488.w309628.left c)
  obtain ⟨T, e⟩ : ∃ T : (Fin c.N → ℂ) →ₗ[ℂ] _, ∀ v ∈ c.Ω, c₁.cd (c.pt v) = T v := ⟨F ∘ₗ c.B.mulVecLin, fun v m =>
    (f _ (c.bij.1 v m).1).symm.trans (congrArg F (v783488.w309628.w929001 c m))⟩
  rw [w800632 c c₁ e h, w800632 c c₁ e w350410]
include hc ce
theorem w663345 (a : D.Hom D' α) {v : Fin c.N → ℂ} (h : v ∈ c.Ω) {G : Matrix (Fin c'.N) (Fin D'.n) ℂ}
    (e : G * (D'.pm (w343542 α *ᵥ c.pt v) * c'.B) = 1) : HasFDerivAt (fun v => c'.cd (w343542 α *ᵥ c.pt v))
      (LinearMap.toContinuousLinearMap (G * ((w343542 α).map ofReal * (D.pm (c.pt v) * c.B))).mulVecLin) v := by
  have a1 : (w343542 α).map ofReal * D.w046811 (c.pt v) = D'.w046811 (w343542 α *ᵥ c.pt v) * (w343542 α).map ofReal := by
    rw [w063846.w046811, w063846.w046811, L.w108612, L.w108612]
    exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (L.w381899 a _)).trans (Matrix.map_mul (f := ofRealHom)))
  have a2 : (w343542 α).map ofReal * D.pm (c.pt v) = D'.pm (w343542 α *ᵥ c.pt v) * (w343542 α).map ofReal := by
    simp only [w063846.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc, a1]
  have m : ∀ x ∈ c.Ω, w343542 α *ᵥ c.pt x ∈ D'.X := fun x hx => a.2 _ (c.bij.1 x hx).1
  generalize w343542 α = g at *
  obtain ⟨F, -, hF⟩ := v783488.w309628.left c'
  have o := c.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.w464246.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v ((v783488.w690583.v957874 (F.restrictScalars ℝ) _).comp
      (v783488.w690583.w360852 hc ce w350410 (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, w066881, -⟩ := c'.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c'.pt) (f := fun v => c'.cd (g *ᵥ c.pt v)) v
    (c'.w464246.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c'.bij.2 _ (m x hx)).2.1))
  refine hasFDerivAt_of_restrictScalars ℝ d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)
  have e2 : fderiv ℝ c'.pt (c'.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
    congrArg (· w) e1
  have l := lam c' hc ce m1 (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v w)
  rw [e2, w066881, L.w801708, mulVec_mulVec, ← a2, ← mulVec_mulVec, lam c hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]
theorem w930466 (a : D.Hom D' α) {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : DifferentiableAt ℂ (fun v => c'.cd (v159054 α (c.pt v))) v :=
  let ⟨_, e, _⟩ := v099498 c' hc ce (a.2 _ (c.bij.1 v h).1)
  (w663345 c c' hc ce a h e).differentiableAt
theorem v113546 (a : D.Hom D' α) (h : y ∈ D.X) {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : w295602 D'.n ℝ → F}
    (d : DifferentiableAt ℂ (fun v => f (c'.pt v)) (c'.cd (v159054 α y))) : fderiv ℂ (fun v => f (v159054 α (c.pt v))) (c.cd y) =
      (fderiv ℂ (fun v => f (c'.pt v)) (c'.cd (v159054 α y))).comp (fderiv ℂ (fun v => c'.cd (v159054 α (c.pt v))) (c.cd y)) := by
  obtain ⟨m, e, -⟩ := c.bij.2 y h
  generalize c.cd y = v at m e
  subst e
  exact ((HasFDerivAt.comp v (f := fun v => c'.cd (v159054 α (c.pt v))) d.hasFDerivAt (w930466 c c' hc ce a m).hasFDerivAt).congr_of_eventuallyEq
    ((c.op.1.eventually_mem m).mono fun u k => congrArg f (c'.bij.2 _ (a.2 _ (c.bij.1 u k).1)).2.1.symm)).fderiv
theorem w257598 (c'' : w122178 E) {β : Matrix (Fin E.n) (Fin D'.n) ℚ} (a : D.Hom D' α) (b : D'.Hom E β) (h : y ∈ D.X) :
    w473444 c c'' (β * α) y = w473444 c' c'' β (v159054 α y) * w473444 c c' α y := by
  simp only [w473444, w354353]
  rw [v113546 c c' hc ce a h (f := fun x => c''.cd (v159054 β x)) (w930466 c' c'' hc ce b (c'.bij.2 _ (a.2 y h)).1)]
  exact LinearMap.toMatrix'_comp _ _
include c c' in
theorem w783427 (a : D.Hom D' α) {f : w295602 D'.n ℝ → ℂ} (m : f ∈ D'.w414667) : (fun y => f (v159054 α y)) ∈ D.w414667 := by
  obtain ⟨o, C, k, b⟩ := m
  have mm := fun v (w573381 : v ∈ c.Ω) => c'.bij.2 _ (a.2 _ (c.bij.1 v w573381).1)
  obtain ⟨A, p, e⟩ := (w343542 α).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(w733708 c).2 ((((w733708 c').1 o).comp (fun v m => (w930466 c c' hc ce a m).differentiableWithinAt) fun v w573381 => (mm v w573381).1).congr
    fun v w573381 => congrArg f (mm v w573381).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b (v159054 α y) (a.2 y hy)).trans ?_⟩
  have : ‖v159054 α y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity) (abs_nonneg C)
theorem w665880 (w457948 : v783488.v824674) (a : D.Hom D' α) (q p) : (fun y => w473444 c c' α y q p) ∈ w902096 D := by
  obtain ⟨⟨H, h1, h2, -⟩, H', w860464, -, h3, -⟩ := And.intro (w457948 D c) (w457948 D' c')
  exact w887782 ((h1 _).1 (h2 (fun v => c'.cd (v159054 α (c.pt v)) q) ((h1 _).2
    (w887782 (w783427 c c' hc ce a ((w860464 _).1 (h3 q))) fun y h => by rw [(c.bij.2 y h).2.1])) (Pi.single p 1))) fun y h =>
      (DFunLike.congr_fun (fderiv_apply (w930466 c c' hc ce a (c.bij.2 y h).1) q) _).symm
theorem w708492 (w457948 : v783488.v824674) (a : D.Hom D' α) : (fun y => w396367 (w473444 c c' α y)) ∈ w902096 D := by
  simp only [w396367]
  split_ifs with e
  · simp only [det_apply']
    exact w473002 _ fun σ => (w902096 D).smul_mem (x := fun y => ∏ i, w473444 c c' α y (Fin.cast e (σ i)) i)
      (Finset.prod_fn Finset.univ (fun i y => w473444 c c' α y (Fin.cast e (σ i)) i) ▸ prod_mem fun i _ => w665880 c c' hc ce w457948 a _ i) _
  exact zero_mem _
theorem w641439 {g : w427199 D.n ℚ} (a : D.v463352 D g) (h : y ∈ D.X) : D.w825404 (v083616 g) y * w396367 (w473444 c c g y) = 1 := by
  obtain ⟨m, e, -⟩ := c.bij.2 y h
  obtain ⟨G, g1, g2⟩ := v099498 c hc ce (a.2.2.2 y h)
  rw [w567767, show w473444 c c g y = G * ((w343542 g).map ofReal * (D.pm (c.pt (c.cd y)) * c.B)) from (congrArg (fun A => LinearMap.toMatrix'
    A.toLinearMap) (w663345 c c hc ce a.2.2 m (e.symm ▸ g1)).fderiv).trans (LinearMap.toMatrix'_toLin' _), e,
    show v083616 g = (w343542 g).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm]
  refine w624951.P.v511422 c hc ce (w624951.P.w425014 a) h ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * _) g2).trans ?_))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * _) ((congrArg (· * _) (w595873 (w624951.P.w425014 a).1 y).symm).trans ((Matrix.mul_assoc _ _ _).trans (congrArg _
    (Matrix.mulVec_injective (funext fun x => (mulVec_mulVec _ _ _).symm.trans (w232268 h x))))))

theorem w632206 (w130284 : v783488.w832119) (w457948 : v783488.v824674) : w868753 := fun D D' d α ⟨_, a, β, b, e1, e2, _⟩ => by
  classical
  choose ch _ using w130284
  have i : ∀ {D D' : w063846} {α β}, D.Hom D' α → D'.Hom D β → β * α = 1 → ∀ (c : w122178 D) (c' : w122178 D'), ∀ y ∈ D.X,
      w473444 c' c β (v159054 α y) * w473444 c c' α y = 1 := fun a b e c c' y h => by rw [← w257598 c c' hc ce c a b h, e, w538809 c h]
  have n : ∀ (c : w122178 D) (c' : w122178 D'), c.N = c'.N := fun c c' => (v115716 (i a b e1 c c' _ w350410)).antisymm (v115716 (i b a e2 c' c _ w350410))
  have u : ∀ (c : w122178 D) (c' : w122178 D'), ∀ y ∈ D.X, w396367 (w473444 c' c β (v159054 α y)) * w396367 (w473444 c c' α y) = 1 := fun c c' y h => by
    rw [← w788577 (n c c') (n c c').symm, i a b e1 c c' y h, w567767, det_one]
  have z := fun y h => right_ne_zero_of_mul_eq_one (u (ch D) (ch D') y h)
  refine ⟨fun y => if y ∈ D.X then (w396367 (w473444 (ch D) (ch D') α y))⁻¹ else 1, w887782 (w783427 (ch D) (ch D') hc ce a
    (w708492 _ _ hc ce w457948 b)) fun y h => (if_pos h).trans (eq_inv_of_mul_eq_one_left (u _ _ y h)).symm, w887782
      (w708492 _ _ hc ce w457948 a) fun y h => (congrArg _ (if_pos h)).trans (inv_inv _), fun y h => (if_pos h).trans_ne
        (inv_ne_zero (z y h)), ?_, fun f => w783427 (ch D) (ch D') hc ce a, fun g g' p p' e y h => ?_, fun c c' => ?_⟩
  · rintro rfl rfl
    exact funext fun y => ite_eq_right_iff.2 fun h => by rw [w538809 _ h, w567767, det_one, inv_one]
  · have := (w257598 _ (ch D) hc ce (ch D') p.2.2 a h).symm.trans (e ▸ w257598 (ch D) (ch D') hc ce (ch D') a p'.2.2 h)
    replace this := (w788577 (n _ _).symm rfl _ _).symm.trans ((congrArg w396367 this).trans (w788577 rfl (n _ _).symm _ _))
    beta_reduce
    rw [if_pos h, if_pos (show v159054 g y ∈ D.X from p.2.2.2 y h), eq_inv_of_mul_eq_one_left (w641439 (ch D) hc ce p h),
      eq_inv_of_mul_eq_one_left (w641439 (y := v159054 α y) (ch D') hc ce p' (a.2 y h)), ← mul_inv, ← mul_inv, this]
  have k : ∀ y ∈ D.X, w396367 (w473444 c c' α y) = w396367 (w473444 (ch D') c' 1 D'.y₀) * w396367 (w473444 c (ch D) 1 D.y₀) * w396367 (w473444 (ch D) (ch D') α y) := fun y h => by
    have := w257598 c (ch D) hc ce (ch D') w616951 a h
    rw [Matrix.mul_one, w221738, w725722 c _ h] at this
    rw [mul_right_comm, mul_assoc, ← w788577 (n _ _).symm ((n _ c').trans (n c c').symm), ← this, ← w725722 _ c' (a.2 y h),
      ← w788577 ((n c c').symm.trans (n c _)) (n c _).symm]
    exact congrArg w396367 ((congrArg (w473444 c c' · y) α.one_mul.symm).trans (w257598 c _ hc ce c' a w616951 h))
  refine ⟨congrArg (· + 1) (n c c').symm, _, left_ne_zero_of_mul ((k _ w350410).symm.trans_ne (right_ne_zero_of_mul_eq_one
    (u c c' _ w350410))), fun f m y h => ?_⟩
  beta_reduce
  rw [if_pos h, mul_inv_eq_iff_eq_mul₀ (z y h), mul_right_comm, ← k y h, mul_comm]
  refine .trans (congrArg det (congrArg of (funext fun i => congrArg _ (funext fun p => ?_)))) (w234075 _ (fun i => f i (v159054 α y))
    (fun i p => fderiv ℂ (fun v => f i (c'.pt v)) (c'.cd (v159054 α y)) (Pi.single p 1)) _)
  rw [v113546 c c' hc ce a h (((w733708 c').1 (m i).1).differentiableAt (c'.op.1.mem_nhds (c'.bij.2 _ (a.2 y h)).1)),
    ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ _ (c.cd y) _), map_sum]
  exact Finset.sum_congr rfl fun q _ => (map_smul _ _ _).trans (mul_comm _ _)

end w581521.v132643.G
