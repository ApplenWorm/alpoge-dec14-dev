import P.M03990
import P.M94957

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w298079
open Matrix Complex Filter Topology
open w581521.N (v298013 w165337 w781405 w722121)
open w581521.N.w019269 (w508730 w863079 w356276 w402188 w165106 v449048 w496204)
open w581521.w964983.P (w350410 w667821 E w984706 w737117)
open w581521.v783488.w690583 (v957874)
variable {D : w063846} {x y y' : w295602 D.n ℝ} {ξ η Z : w295602 D.n ℂ} {G : w427199 D.n ℂ} {f : w585939 D} {k : ℕ} {φ : w295602 D.n ℂ → ℂ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {a b K P P' Q Q' g g' M : Matrix κ κ ℂ}
theorem w881442 (c : b * a = a * b) (h0 : b ^ 3 = 0) (h1 : (a + b) ^ 3 = 0) (h2 : (a - b) ^ 3 = 0) : a * (a * b) = 0 := by
  have c' : ∀ X, b * (a * X) = a * (b * X) := fun X => by rw [← mul_assoc, c, mul_assoc]
  simp only [pow_three, mul_add, add_mul, mul_sub, sub_mul, c, c'] at h0 h1 h2
  linear_combination (norm := module) (6 : ℂ)⁻¹ • h1 - (6 : ℂ)⁻¹ • h2 - (3 : ℂ)⁻¹ • h0
theorem v757872 (u : K.det ≠ 0) (hP : Pᵀ * K = K * P') (hQ : Qᵀ * K = K * Q') (hg : gᵀ * K = K * g') :
    Q * (g * P) = g * P ↔ P' * g' * Q' = P' * g' := by
  have e1 : (g * P)ᵀ * K = K * (P' * g') := by rw [transpose_mul, mul_assoc, hg, ← mul_assoc, hP, mul_assoc]
  have e2 : (Q * (g * P))ᵀ * K = K * (P' * g' * Q') := by rw [transpose_mul, mul_assoc, hQ, ← mul_assoc, e1, mul_assoc]
  exact ⟨fun h => N.w019269.w700275 u (by rw [← e2, ← e1, h]), fun h => transpose_injective (N.w019269.w165959 u (by rw [e2, e1, h]))⟩
theorem w476725 (h : w737117 P Q g) (k : P * (M * P) = M * P) : (Q * (g * M * g⁻¹)).trace = (P * M).trace := by
  have e : g * M * g⁻¹ * Q = g * P * (M * P) * g⁻¹ * Q := by
    rw [mul_assoc g P, k, mul_assoc _ g⁻¹, mul_assoc _ g⁻¹, ← mul_assoc g, mul_assoc _ P, h.b]
  rw [trace_mul_comm, e, trace_mul_comm, ← mul_assoc, ← mul_assoc Q, h.a, trace_mul_comm, mul_assoc g,
    nonsing_inv_mul_cancel_left _ _ h.u, k, trace_mul_comm]
end
theorem w597808 (y : w295602 D.n ℝ) : (D.v132842 y)ᵀ * w825663 D.L ℂ = w825663 D.L ℂ * D.pm y := by
  have := congrArg transpose (N.w019269.w518331 (v337716 y))
  rw [transpose_mul, transpose_mul, transpose_transpose, L.w804354] at this
  exact this.symm
theorem w655450 (hy : y ∈ D.X) (h : D.pm y *ᵥ Z = 0) : D.v132842 y * (ad D.L ℂ Z * D.v132842 y) = ad D.L ℂ Z * D.v132842 y :=
  (v757872 (L.w084195 D.mem) (w597808 y) (w597808 y) ((L.w003932 Z).trans (mul_neg _ _).symm)).2 (by
    rw [mul_neg, neg_mul]
    exact congrArg _ (N.w019269.w833793 (N.w019269.w778835 hy) h))
theorem w543663 (σ : ℂ →+* ℂ) (a : v298013 D G) (m : w737117 ((D.v132842 y).map σ) (D.v132842 y') G) :
    (D.pm y).map σ * G⁻¹ * D.pm y' = (D.pm y).map σ * G⁻¹ ∧ D.pm y' * G * (D.pm y).map σ = D.pm y' * G := by
  have s : (w825663 D.L ℂ).map σ = w825663 D.L ℂ := Matrix.ext fun _ _ => map_intCast σ _
  have p : ((D.v132842 y).map σ)ᵀ * w825663 D.L ℂ = w825663 D.L ℂ * (D.pm y).map σ := by
    rw [← s, ← Matrix.map_mul, ← w597808, Matrix.map_mul]; rfl
  have u := mul_nonsing_inv _ a.1
  have k : ∀ g g' : w427199 D.n ℂ, v298013 D g → g * g' = 1 → gᵀ * w825663 D.L ℂ = w825663 D.L ℂ * g' := fun g g' a e =>
    ((congrArg (· * g') (N.w019269.w617032 a)).symm.trans (by rw [mul_assoc, e, mul_one])).symm
  exact ⟨(v757872 (L.w084195 D.mem) p (w597808 y') (k _ _ a u)).1 m.a,
    (v757872 (L.w084195 D.mem) (w597808 y') p (k _ _ (v449048 a u) (nonsing_inv_mul _ a.1))).1 m.b⟩
theorem v537254 (σ : ℂ →+* ℂ) (hy : y ∈ D.X) (a : v298013 D G) (m : w737117 ((D.v132842 y).map σ) (D.v132842 y') G) (Z : w295602 D.n ℂ) :
    (D.pm y *ᵥ Z = 0 ↔ D.pm y' *ᵥ G *ᵥ (σ ∘ Z) = 0) ∧
      (D.pm y *ᵥ Z = 0 → σ (D.v132842 y * ad D.L ℂ Z).trace = (D.v132842 y' * ad D.L ℂ (G *ᵥ (σ ∘ Z))).trace) := by
  obtain ⟨d1, d2⟩ := w543663 σ a m
  refine ⟨⟨fun h => ?_, fun h => funext fun i => σ.injective ?_⟩, fun h => ?_⟩
  · rw [mulVec_mulVec, ← d2, ← mulVec_mulVec, w045393, h]
    exact (congrArg _ (funext fun _ => map_zero σ)).trans (mulVec_zero _)
  · have := congrArg (· *ᵥ G *ᵥ (σ ∘ Z)) d1
    simp only [← mulVec_mulVec, h, mulVec_zero] at this
    rw [mulVec_mulVec _ G⁻¹, nonsing_inv_mul _ a.1, one_mulVec, w045393] at this
    exact (congrFun this i).symm.trans (map_zero σ).symm
  · rw [← mul_nonsing_inv_cancel_right G (ad D.L ℂ (G *ᵥ _)) a.1, ← a.2, w600122,
      w476725 m (by rw [← Matrix.map_mul, ← Matrix.map_mul, w655450 hy h]), ← Matrix.map_mul]
    exact map_sum σ _ _
theorem w972899 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {u j : F → ℂ} {p : F} (hu : DifferentiableAt ℂ u p)
    (hj : DifferentiableAt ℂ j p) (n : j p ≠ 0) (W : F) :
    fderiv ℂ (fun q => u q / j q ^ k) p W = (fderiv ℂ u p W - k * (fderiv ℂ j p W / j p) * u p) / j p ^ k := by
  have := (hu.hasFDerivAt.mul (((hasDerivAt_pow k (j p)).inv (pow_ne_zero k n)).comp_hasFDerivAt p hj.hasFDerivAt)).fderiv
  refine (DFunLike.congr_fun this W).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp, Pi.inv_apply]
  cases k
  · simp
  · rw [Nat.add_sub_cancel]
    field_simp
    ring

variable (D) in
def v918804 : w295602 D.n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (D.v132842 D.y₀) ∘ₗ L.w447472 D.L ℂ)
variable (K : w151962 D)
def v599770 : w295602 D.n ℂ →L[ℂ] Fin K.N → ℂ := LinearMap.toContinuousLinearMap K.A.mulVecLin
theorem w475575 (z : ℂ × w295602 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) :
    K.V z p = (p.1 * (z.1 - v918804 D (D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2)), v599770 K (D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2)) := rfl
theorem v567050 (v : Fin K.N → ℂ) : D.pm D.y₀ *ᵥ K.B *ᵥ v = K.B *ᵥ v := by rw [mulVec_mulVec, K.op.2.2.2.2]
theorem w854309 (Z : w295602 D.n ℂ) : K.B *ᵥ v599770 K Z = D.pm D.y₀ *ᵥ Z := (mulVec_mulVec _ _ _).trans (by rw [K.w085426.2])
theorem w587547 (v : Fin K.N → ℂ) : v599770 K (K.B *ᵥ v) = v := (mulVec_mulVec v K.A K.B).trans (by rw [K.w085426.1, one_mulVec])
theorem w804643 (h : D.pm D.y₀ *ᵥ Z = 0) : v599770 K Z = 0 := by rw [← w587547 K (v599770 K Z), w854309, h, map_zero]
theorem w571971 (h : D.pm D.y₀ *ᵥ ξ = ξ) : D.pm D.y₀ *ᵥ (-ξ) = -ξ := by rw [mulVec_neg, h]
omit K in
theorem w074524 (h : D.pm D.y₀ *ᵥ ξ = ξ) (k : D.pm D.y₀ *ᵥ η = η) : ad D.L ℂ ξ *ᵥ η = 0 := by
  rw [← k, mulVec_mulVec]
  exact (congrArg (· *ᵥ η) (N.w019269.w626825 (N.w019269.w778835 w350410) h)).trans (zero_mulVec _)
theorem w502328 (z : ℂ × w295602 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : AnalyticAt ℂ (K.V z) p :=
  have b : AnalyticAt ℂ (fun q : ℂ × (Fin K.N → ℂ) => D.e2 (-(K.B *ᵥ q.2)) *ᵥ z.2) p :=
    w402188.1 ((w863079.e2 (w402188.2 ((v957874 K.B.mulVecLin _).comp analyticAt_snd)).v480196).v481252 (w863079.const _))
  (analyticAt_fst.mul (analyticAt_const.sub (((v918804 D).analyticAt _).comp b))).prod (((v599770 K).analyticAt _).comp b)
theorem w623800 (a : ℂ) (v : Fin K.N → ℂ) (p : ℂ × (Fin K.N → ℂ)) : K.V (a, K.B *ᵥ v) p = (p.1 * a, v) := by
  rw [w475575, w000978 (w571971 (v567050 K _)) (v567050 K _), w587547, show v918804 D (K.B *ᵥ v) = 0 from
    (congrArg trace (w094153 (v567050 K v))).trans (trace_zero _ _), sub_zero]
theorem w034267 (z : ℂ × w295602 D.n ℂ) (s : ℂ) {v : Fin K.N → ℂ} (h : DifferentiableAt ℂ (fun v => f (K.pt v)) v) :
    w269440 K.V z (K.hat k f) (s, v) = s ^ k * (k * z.1 * f (K.pt v) + (fderiv ℂ (fun v => f (K.pt v)) v
      (v599770 K (D.e2 (-(K.B *ᵥ v)) *ᵥ z.2)) - k * v918804 D (D.e2 (-(K.B *ᵥ v)) *ᵥ z.2) * f (K.pt v))) := by
  have := (((hasDerivAt_pow k s).comp_hasFDerivAt (s, v) (hasFDerivAt_fst (𝕜 := ℂ) (p := (s, v)))).mul
    (h.hasFDerivAt.comp (s, v) (hasFDerivAt_snd (𝕜 := ℂ) (p := (s, v))))).fderiv
  refine (DFunLike.congr_fun this _).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp, w475575,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  cases k
  · simp
  · rw [Nat.add_sub_cancel]
    ring
theorem w421005 (hy : y ∈ D.X) (h : DifferentiableAt ℂ (fun v => f (K.pt v)) (K.cd y)) : K.w614456 k Z f y =
    fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (v599770 K (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ Z)) -
      k * v918804 D (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ Z) * f y := by
  rw [w151962.w614456, w034267 K _ _ h, (K.bij.2 y hy).2.1]; simp
theorem w153259 (hy : y ∈ D.X) : Tendsto K.pt (𝓝 (K.cd y)) (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2
  ⟨(K.w464246.1 _ (K.bij.2 y hy).1).continuousAt.tendsto.mono_right (le_of_eq (congrArg 𝓝 (K.bij.2 y hy).2.1)),
    (K.op.1.eventually_mem (K.bij.2 y hy).1).mono fun v h => (K.bij.1 v h).1⟩
theorem v208099.v749107 (h : v208099 φ f y) (hy : y ∈ D.X) : (fun v => f (K.pt v)) =ᶠ[𝓝 (K.cd y)] fun v => φ (K.B *ᵥ v) := by
  filter_upwards [(w153259 K hy).eventually h.2, K.op.1.eventually_mem (K.bij.2 y hy).1] with v a b
  rw [a, ← (K.bij.2 _ (K.bij.1 v b).1).2.2, (K.bij.1 v b).2]
theorem w102694 (hy : y ∈ D.X) : w608761 D f y ↔ AnalyticAt ℂ (fun v => f (K.pt v)) (K.cd y) :=
  have e : ∀ x ∈ D.X, v599770 K (D.co D.y₀ x) = K.cd x := fun x h => by rw [← (K.bij.2 x h).2.2, w587547]
  ⟨fun ⟨_, h⟩ => (h.1.comp_of_eq (v957874 K.B.mulVecLin _) (K.bij.2 y hy).2.2).congr (v208099.v749107 K h hy).symm,
    fun h => ⟨_, h.comp_of_eq ((v599770 K).analyticAt _) (e y hy), eventually_nhdsWithin_of_forall fun x hx =>
      congrArg f ((congrArg K.pt (e x hx)).trans (K.bij.2 x hx).2.1).symm⟩⟩
theorem w151830 (hy : y ∈ D.X) (h : w608761 D f y) (s : ℂ) : AnalyticAt ℂ (K.hat k f) (s, K.cd y) :=
  (analyticAt_fst.pow k).mul (((w102694 K hy).1 h).comp_of_eq analyticAt_snd rfl)
theorem w652194 (hy : y ∈ D.X) {s : ℂ} (n : s ≠ 0) (h : AnalyticAt ℂ (K.hat k f) (s, K.cd y)) : w608761 D f y :=
  (w102694 K hy).2 ((analyticAt_const.mul (h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)).congr
    (.of_forall fun v => inv_mul_cancel_left₀ (pow_ne_zero k n) (f (K.pt v))))
theorem w525582 (hy : y ∈ D.X) (h : w608761 D f y) (s : ℂ) (z : ℂ × w295602 D.n ℂ) :
    w269440 K.V z (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k ((k * z.1) • f + K.w614456 k z.2 f) := by
  filter_upwards [continuousAt_snd.tendsto.eventually (((w102694 K hy).1 h).eventually_analyticAt.and
    (K.op.1.eventually_mem (K.bij.2 y hy).1))] with q ⟨a, b⟩
  obtain ⟨m, e⟩ := K.bij.1 _ b
  rw [w151962.hat, Pi.add_apply, w421005 K m (e.symm ▸ a.differentiableAt), e]
  exact w034267 K z q.1 a.differentiableAt
theorem w908218 : D.v132842 D.y₀ = K.B.map star * K.A.map star ∧ K.A.map star * K.B.map star = 1 := by
  refine ⟨Eq.trans ?_ ((congrArg (·.map (starRingEnd ℂ)) K.w085426.2.symm).trans (Matrix.map_mul (f := starRingEnd ℂ))),
    (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans
    ((congrArg (·.map (starRingEnd ℂ)) K.w085426.1).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
  rw [w063846.v132842, w063846.pm, N.w019269.w307075, show (ad D.L ℝ D.y₀).map ofReal ^ 2 = (ad D.L ℝ D.y₀ ^ 2).map ofReal from
    (map_pow ofRealHom.mapMatrix _ 2).symm]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_sub, conj_I,
    conj_ofReal, map_inv₀, map_ofNat]
  ring
theorem w434881 (G : w427199 D.n ℂ) (y : w295602 D.n ℝ) : D.w825404 G y = (K.A.map star * G * E D y * K.B.map star).det := by
  rw [w063846.w825404, (w908218 K).1, show ∀ (A : Matrix (Fin K.N) _ ℂ) (B : Matrix _ (Fin K.N) ℂ), B * A * G * E D y * (B * A) + (1 - B * A) =
    1 + B * ((A * G * E D y * B - 1) * A) from fun A B => by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.one_mul]
      abel, det_one_add_mul_comm, Matrix.mul_assoc (_ - 1), (w908218 K).2, mul_one, add_sub_cancel]
theorem w742287 (w457948 : v783488.v824674) (h : f ∈ D.w414667) : K.w614456 k Z f ∈ D.w414667 := by
  obtain ⟨𝓗, m, d, c, a⟩ := w457948 D K.tow122178
  have cg : ∀ f f' : w585939 D, f ∈ D.w414667 → (∀ y ∈ D.X, f' y = f y) → f' ∈ D.w414667 := fun f f' ⟨⟨φ, a, b⟩, C, k, c⟩ e =>
    ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ c y hy⟩
  have F : (fun v => f (K.pt v)) ∈ 𝓗 := (m _).2 (cg _ _ h fun y hy => congrArg f (K.bij.2 y hy).2.1)
  have b : w863079 𝓗 fun v => D.e2 (-(K.B *ᵥ v)) *ᵥ Z := (w863079.e2 (w863079.v480196 (v := fun v => K.B *ᵥ v) fun i =>
    w496204 (fun j => 𝓗.algebraMap_mem (K.B i j)) c)).v481252 (w863079.const _)
  have l : ∀ (v : Fin K.N → ℂ), v = ∑ i, v i • Pi.single i (1 : ℂ) := fun v => by ext j; simp [Pi.single_apply]
  refine cg _ _ ((m _).1 (sub_mem (w496204 (f := fun i v => v599770 K (D.e2 (-(K.B *ᵥ v)) *ᵥ Z) i)
    (fun i => w496204 (fun j => 𝓗.algebraMap_mem (K.A i j)) b) fun i => d _ F (Pi.single i 1)) (mul_mem (mul_mem
      (𝓗.algebraMap_mem k) (w496204 b fun i => 𝓗.algebraMap_mem (v918804 D (Pi.single i 1)))) F))) fun y hy => ?_
  rw [w421005 K hy ((a f).1 h.1 _ (K.bij.2 y hy).1).differentiableAt, l (v599770 K _), map_sum, congrArg (v918804 D) (v072991 _), map_sum]
  simp [(K.bij.2 y hy).2.1]

variable (w109143 : w781405)
include w109143
theorem v509967 (h : D.pm D.y₀ *ᵥ ξ = ξ) : ad D.L ℂ ξ ^ 3 = 0 := ((w109143 D).2.2 _ w350410).2.1 _ h
theorem w781436 (z : ℂ × w295602 D.n ℂ) (p q : ℂ × (Fin K.N → ℂ)) {b : w295602 D.n ℂ} (hb : D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2 = b) :
    fderiv ℂ (K.V z) p q = (q.1 * (z.1 - v918804 D b) + p.1 * v918804 D (ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b),
      -v599770 K (ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b)) := by
  have c : ad D.L ℂ (K.B *ᵥ q.2) * ad D.L ℂ (K.B *ᵥ p.2) = ad D.L ℂ (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) := by
    rw [← sub_eq_zero, ← L.w343292, w074524 (v567050 K _) (v567050 K _), L.w611040]
  have t := w881442 c (v509967 w109143 (v567050 K _)) (by rw [← L.w512220, ← mulVec_add, v509967 w109143 (v567050 K _)])
    (by rw [← L.w550753, ← mulVec_sub, v509967 w109143 (v567050 K _)])
  obtain ⟨w, hw⟩ : ∃ w, ∀ s : ℂ, D.e2 (-(K.B *ᵥ (p.2 + s • q.2))) *ᵥ z.2 = b + s • (s • w - ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b) := by
    refine ⟨((2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2) *ᵥ z.2, fun s => ?_⟩
    rw [← hb, mulVec_mulVec z.2, ← smul_mulVec, ← sub_mulVec, ← smul_mulVec, ← add_mulVec]
    congr 1
    simp only [w063846.e2, mulVec_add, mulVec_smul, L.w846479, L.w512220, L.w758509, sq, mul_neg, neg_mul, neg_neg, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, mul_one, c, w964983.P.w433438 c, mul_assoc, t]
    module
  generalize ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b = r at hw ⊢
  refine (N.w019269.v460242 (c := K.V z p) (ψ := fun s => (q.1 * (z.1 - v918804 D (b + s • (s • w - r))) - p.1 * v918804 D (s • w - r),
    v599770 K (s • w - r))) (w502328 K z p).differentiableAt (by fun_prop) fun s => ?_).trans (by simp)
  rw [w475575, w475575, Prod.snd_add, Prod.smul_snd, hw, hb]
  refine Prod.ext ?_ (by simp)
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, map_add, map_smul]
  ring
theorem w801857 (u z : ℂ × w295602 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) :
    VectorField.lieBracket ℂ (K.V u) (K.V z) p = -K.V (0, ad D.L ℂ u.2 *ᵥ z.2) p := by
  have a := (w109143 D).1 _ (v509967 w109143 (w571971 (v567050 K p.2)))
  rw [VectorField.lieBracket, w781436 K w109143 z p _ rfl, w781436 K w109143 u p _ rfl, w475575, w475575, w475575, L.w954675.w059037 a.2]
  generalize D.e2 _ *ᵥ u.2 = a
  generalize D.e2 _ *ᵥ z.2 = b
  have q : ∀ a, D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ a = D.pm D.y₀ *ᵥ a := fun a => by rw [← w854309 K a, v567050]
  have z : ∀ a, D.pm D.y₀ *ᵥ (a - D.pm D.y₀ *ᵥ a) = 0 := fun a => by rw [mulVec_sub, q, sub_self]
  have e : ad D.L ℂ a *ᵥ b = ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b) + ad D.L ℂ (D.pm D.y₀ *ᵥ a) *ᵥ b -
      ad D.L ℂ (D.pm D.y₀ *ᵥ b) *ᵥ a := by
    rw [L.w550753, sub_mulVec, mulVec_sub, mulVec_sub, w074524 (q a) (q b), L.w605519 a (_ *ᵥ b)]
    abel
  have e1 : v599770 K (ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b)) = 0 := w804643 K (by
    rw [mulVec_mulVec, ← show D.pm D.y₀ * _ * D.pm D.y₀ = D.pm D.y₀ * _ from N.w019269.w833793 (N.w019269.w778835 w350410) (z a),
      ← mulVec_mulVec, z, mulVec_zero])
  have e2 : v918804 D (ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b)) = 0 := by
    have k : ∀ A B : w427199 D.n ℂ, D.v132842 D.y₀ * (B * D.v132842 D.y₀) = B * D.v132842 D.y₀ →
        (D.v132842 D.y₀ * (A * B)).trace = (A * D.v132842 D.y₀ * (B * D.v132842 D.y₀)).trace := fun A B h => by
      rw [trace_mul_comm, mul_assoc, mul_assoc, h]
    show (D.v132842 D.y₀ * ad D.L ℂ _).trace = 0
    rw [L.w343292, mul_sub, trace_sub, k _ _ (w655450 w350410 (z a)), k _ _ (w655450 w350410 (z b)), trace_mul_comm, sub_self]
  simp only [w854309]
  rw [e, map_sub, map_add, map_sub, map_add, e1, e2]
  exact Prod.ext (by simp only [Prod.fst_sub, Prod.fst_neg]; ring) (by simp only [Prod.snd_sub, Prod.snd_neg]; abel)

variable (ch : w722121)
include ch
theorem w463060 (hy : y ∈ D.X) : v918804 D (D.e2 (-D.co D.y₀ y) *ᵥ Z) = la D Z (D.co D.y₀ y) := by
  have i := w535235 ch hy
  show (D.v132842 D.y₀ * ad D.L ℂ _).trace = _
  rw [L.w954675.w819044 (v449048 (w667821 ch w109143 hy).1 (mul_eq_one_comm.1 i)).2 i, ← mul_assoc, ← mul_assoc,
    w964983.P.w925231 w350410 (w571971 (w073250 ch hy)), la, ← mul_assoc, trace_mul_comm _ (D.v132842 D.y₀), ← mul_assoc, ← mul_assoc, w964983.P.w529629 w350410]
theorem w631345 (hy : y ∈ D.X) (h : v208099 φ f y) : K.w614456 k Z f y = T D k Z φ (D.co D.y₀ y) := by
  have e := (K.bij.2 y hy).2.2
  have d := (e ▸ h.1.differentiableAt.hasFDerivAt :).comp (K.cd y)
    (LinearMap.toContinuousLinearMap K.B.mulVecLin).hasFDerivAt
  rw [w421005 K hy ((w102694 K hy).1 ⟨_, h⟩).differentiableAt, (h.v749107 K hy).fderiv_eq, T, V, ← w854309 K, ← w463060 w109143 ch hy,
    h.self hy, ← e]
  exact congrArg (· - _) (DFunLike.congr_fun d.fderiv _)
omit K in
theorem w393737 (w457948 : v783488.v824674) : w950512 := fun D K => by
  refine ⟨w502328 K, fun p => ⟨⟨fun u z => ?_, fun c z => ?_⟩, fun v => (w623800 K 0 v p).trans (by rw [mul_zero])⟩,
    fun u z p F a => ?_, fun _ _ _ => w742287 K w457948, fun y hy => ⟨fun g => w434881 K g y, fun s => ⟨fun Z h => ?_,
      fun k f => ⟨fun n => ⟨fun h => w151830 K hy h s, w652194 K hy n⟩, fun h => w525582 K hy h s⟩⟩⟩⟩
  · simp only [w475575, Prod.fst_add, Prod.snd_add, mulVec_add, map_add, Prod.mk_add_mk]
    exact Prod.ext (by ring) rfl
  · simp only [w475575, Prod.smul_fst, Prod.smul_snd, mulVec_smul, map_smul, Prod.smul_mk, smul_eq_mul]
    exact Prod.ext (by ring) rfl
  · refine (VectorField.fderiv_apply_lieBracket a.contDiffAt le_top (w502328 K z p).differentiableAt
      (w502328 K u p).differentiableAt).symm.trans ?_
    rw [w801857 K w109143, map_neg]; rfl
  · obtain ⟨c1, c2⟩ := v537254 (RingHom.id ℂ) w350410 (w667821 ch w109143 hy).1 (w964983.P.w171605 ch w109143 hy) (D.e2 (-D.co D.y₀ y) *ᵥ Z)
    rw [show E D y *ᵥ (RingHom.id ℂ ∘ (D.e2 (-D.co D.y₀ y) *ᵥ Z)) = Z from (mulVec_mulVec Z (E D y) (D.e2 (-D.co D.y₀ y))).trans (by
      rw [mul_eq_one_comm.1 (w535235 ch hy), one_mulVec])] at c1 c2
    rw [w475575, w475575, (K.bij.2 y hy).2.2, w804643 K (c1.2 h), ← c2 (c1.2 h), mulVec_zero, map_zero, map_zero, sub_zero, zero_sub]
    rfl
omit ch K in
theorem w422388 (hy : y ∈ D.X) (a : v298013 D G) (t : w165337 D G y y') : v481252 D G y = y' :=
  (((w109143 D).2.2 _ hy).2.2.2 _ _ a t).1 _ (Classical.epsilon_spec ⟨y', t⟩)
omit K in
theorem w040329 (w557745 : N.w943397) : w650551 := fun D K G a y hy y' t => by
  have t1 : Tendsto (fun b : w427199 D.n ℂ × w295602 D.n ℝ => b.1 * E D b.2) (𝓝 G ×ˢ 𝓝[D.X] y) (𝓝 (G * E D y)) :=
    tendsto_fst.mul (((w863079.e2 (w402188.2 analyticAt_id)).w464246.continuousAt.tendsto.comp (w816566 ch hy)).comp tendsto_snd)
  refine ⟨w422388 w109143 hy a t, fun O hO => ?_, ?_, fun k f ⟨φ, h⟩ => ?_⟩
  · obtain ⟨Ψ, -, -, q⟩ := v718188 ch w109143 w557745 (w165106 a (w667821 ch w109143 hy).1) ((w112052 ch w109143 hy a).1 t)
    filter_upwards [t1.eventually (q O hO), tendsto_snd.eventually eventually_mem_nhdsWithin] with b r m a'
    obtain ⟨z, o, s, -⟩ := r (w165106 a' (w667821 ch w109143 m).1)
    rw [← w112052 ch w109143 m a'] at s
    rw [w422388 w109143 m a' s]
    exact ⟨s, o⟩
  · have c : Continuous fun M : w427199 D.n ℂ => D.w825404 M D.y₀ := ((((continuous_const.mul continuous_id).mul continuous_const).mul
      continuous_const).add continuous_const).matrix_det
    rw [w896855]
    exact ((c.tendsto _).comp t1).congr fun b => (w896855 _ _).symm
  obtain ⟨ψ, p1, p2, w042049⟩ := v089970 ch w109143 w557745 hy a t
  have e : ψ (D.co D.y₀ y) = D.co D.y₀ y' := by
    obtain ⟨z, -, s, e⟩ := (p2 _ univ_mem).self_of_nhdsWithin hy
    rw [← e, ← w422388 w109143 hy a s, w422388 w109143 hy a t]
  have j := w621604 (p := D.co D.y₀ y) ((w508730.const G).mul (w863079.e2 (w402188.2 analyticAt_id))) D.y₀
  have n := w399002 ch w109143 hy a t
  have n' := (w896855 G y).symm.trans_ne n
  have u := h.1.comp_of_eq p1 e
  have R : v208099 (fun ξ => φ (ψ ξ) / D.w825404 (G * D.e2 ξ) D.y₀ ^ k) (w367446 D G k f) y := ⟨u.div (j.pow k) (pow_ne_zero k n'), by
    filter_upwards [p2 _ h.2, self_mem_nhdsWithin] with x ⟨z, w617143, w020316, w209388⟩ hx
    rw [w367446, w422388 w109143 hx a w020316, ← w209388, ← w896855]
    exact congrArg (· / _) w617143⟩
  refine ⟨⟨_, R⟩, fun Z => ?_⟩
  have d : fderiv ℂ (fun ξ => φ (ψ ξ)) (D.co D.y₀ y) (V D Z (D.co D.y₀ y)) =
      fderiv ℂ φ (D.co D.y₀ y') (V D (G *ᵥ Z) (D.co D.y₀ y')) := by
    rw [← (w042049 Z).1, ← e]
    exact DFunLike.congr_fun (fderiv_comp _ ((congrArg (DifferentiableAt ℂ φ) e).mpr h.1.differentiableAt) p1.differentiableAt) _
  rw [w631345 K w109143 ch hy R, w367446, w422388 w109143 hy a t, w631345 K w109143 ch t.1 h, T, T, w972899 (u := fun ξ => φ (ψ ξ))
    (j := fun ξ => D.w825404 (G * D.e2 ξ) D.y₀) u.differentiableAt j.differentiableAt n', d, (w042049 Z).2, ← w896855, e,
    mul_div_cancel_right₀ _ n]
  ring

end w581521.w240050.w298079
