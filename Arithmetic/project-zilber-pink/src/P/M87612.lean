import P.M35278

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w298079
open Matrix Complex Filter Topology w551250
open w581521.N (v298013 w165337 w781405 w722121)
open w581521.N.w019269 (w165106 v449048)
open w581521.w964983.P (w350410 w667821 E w737117 w171605 w529629)
variable {D : w063846} {y y' : w295602 D.n ℝ} {f f' f'' g g' : w585939 D} {k l : ℕ} (K : w151962 D) (c : w773707 D)

theorem v252668 {κ : Type} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℂ} (h : A * A = A) :
    ∃ m : ℕ, A.trace = m ∧ (m = 0 → A = 0) := by
  have p : LinearMap.IsProj (LinearMap.range (toLin' A)) (toLin' A) := ⟨fun x => LinearMap.mem_range_self _ x, by
    rintro _ ⟨x, rfl⟩
    rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  exact ⟨_, (trace_toLin'_eq A).symm.trans p.trace, fun z =>
    toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z))⟩
theorem hom {κ : Type} {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (t : ℂ) (v : κ → ℂ) :
    t ^ j * MvPolynomial.eval v P = MvPolynomial.eval (fun i => t * v i) P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = j := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h (MvPolynomial.mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem v182749 {a b d : Type} [Fintype b] (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) (B : Matrix b d ℂ) :
    (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul
theorem w066042 {a : Type} [DecidableEq a] (σ : ℂ ≃+* ℂ) : (1 : Matrix a a ℂ).map σ = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem w961677 {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) : (A.map σ.symm).map σ = A :=
  Matrix.ext fun _ _ => σ.apply_symm_apply _
theorem w645757 (σ : ℂ ≃+* ℂ) (G : w427199 D.n ℂ) (v : w295602 D.n ℂ) : σ ∘ (G *ᵥ v) = G.map σ *ᵥ (σ ∘ v) :=
  (w045393 (σ : ℂ →+* ℂ) G v).symm

def w403562 (w : List (ℂ × w295602 D.n ℂ)) (k : ℕ) (f : w585939 D) (y : w295602 D.n ℝ) : ℂ := w636601 K.V w (K.hat k f) (1, K.cd y)
theorem w545099 {F : ℂ × (Fin K.N → ℂ) → ℂ} {p} (h : AnalyticAt ℂ F p) (a : ℂ) (w) : w636601 K.V w (a • F) =ᶠ[𝓝 p] a • w636601 K.V w F := by
  induction w with
  | nil => rfl
  | cons x w ih => exact (w036388 ih).trans ((w338298 (w502328 K) h w).eventually_analyticAt.mono fun q b =>
      DFunLike.congr_fun (fderiv_const_smul b.differentiableAt a) _)
theorem w862024 (a : ℂ) : K.hat k (a • f) = a • K.hat k f := funext fun _ => mul_left_comm _ _ _
theorem w238930 (hy : y ∈ D.X) (h : w608761 D f y) (a : ℂ) (w) : w403562 K w k (a • f) y = a * w403562 K w k f y := by
  rw [w403562, w862024]; exact (w545099 K (w151830 K hy h 1) a w).eq_of_nhds
theorem w498388 (h : w608761 D f y) (a : ℂ) : w608761 D (a • f) y :=
  let ⟨_, p, q⟩ := h
  ⟨_, (analyticAt_const (v := a)).mul p, q.mono fun _ e => congrArg (a * ·) e⟩
theorem v563462 (hy : y ∈ D.X) (h : w608761 D f y) (s : ℂ) (w) : w636601 K.V w (K.hat k f) (s, K.cd y) = s ^ k * w403562 K w k f y := by
  let Φ := (s • ContinuousLinearMap.fst ℂ ℂ (Fin K.N → ℂ)).prod (ContinuousLinearMap.snd ℂ ℂ (Fin K.N → ℂ))
  have := (pull (τ := id) (p := (1, K.cd y)) (p' := (s, K.cd y)) (w502328 K) (Φ.analyticAt _) (Prod.ext (mul_one s) rfl) (fun x => .of_forall fun q =>
    (DFunLike.congr_fun Φ.fderiv _).trans (Prod.ext (mul_assoc _ _ _).symm rfl)) (w151830 K (k := k) hy h s)).2.2 w
  rw [List.map_id, show K.hat k f ∘ Φ = K.hat k (s ^ k • f) from funext fun q =>
    (congrArg (· * _) ((mul_pow s q.1 k).trans (mul_comm _ _))).trans (mul_assoc _ _ _)] at this
  exact this.symm.trans (w238930 K hy h _ w)
theorem w756365 : K.J c k f f' ↔ w608761 D f c.y ∧ w608761 D f' c.y' ∧
    ∀ w, c.σ (w403562 K w k f c.y) = c.s ^ k * w403562 K (w.map c.τ) k f' c.y' :=
  ⟨fun h => have b := w652194 K c.ok.2.1 c.ok.2.2.2.1 h.2.1
    ⟨w652194 K c.ok.1 one_ne_zero h.1, b, fun w => (h.2.2 w).trans (v563462 K c.ok.2.1 b _ _)⟩,
  fun ⟨a, b, h⟩ => ⟨w151830 K c.ok.1 a _, w151830 K c.ok.2.1 b _, fun w => (h w).trans (v563462 K c.ok.2.1 b _ _).symm⟩⟩
theorem w603496 (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) (s : ℂ) : K.hat k f =ᶠ[𝓝 (s, K.cd y)] K.hat k g :=
  (((w153259 K hy).comp (continuousAt_snd (p := (s, K.cd y))).tendsto).eventually e).mono fun q a => congrArg (q.1 ^ k * ·) a
theorem ring : ∃ S : Subring _, (∀ F F', (F, F') ∈ S ↔ K.G c F F') ∧ ∀ a, ((fun _ => a), fun _ => c.σ a) ∈ S :=
  ⟨_, fun F F' => ⟨const (w502328 K) 0 (F, F'), fun h => Subring.subset_closure (Or.inr h)⟩, fun a =>
    Subring.subset_closure (Or.inr (const (w502328 K) a _ (Subring.subset_closure (Or.inl rfl))))⟩
theorem w898265 (s : Function.Surjective c.τ) (h : K.J c k f f') : K.J c k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'' := by
  refine ⟨fun h' => ?_, fun e => w626627.congr h .rfl (w603496 K c.ok.2.1 e _)⟩
  obtain ⟨S, m, -⟩ := ring K c
  have z := w626627.v665726 (w502328 K) ((m _ _).1 (sub_mem ((m _ _).2 h) ((m _ _).2 h'))) (fun q => (s (q.1 / c.s, K.B *ᵥ q.2)).imp
    fun x e => (congrArg (K.V · _) e).trans ((w623800 K _ _ _).trans (Prod.ext (mul_div_cancel₀ _ c.ok.2.2.2.1) rfl)))
    (.of_eq (sub_self _))
  filter_upwards [(tendsto_const_nhds.prodMk_nhds (K.w464246.2 _ c.ok.2.1)).eventually z, self_mem_nhdsWithin] with x e hx
  have e : c.s ^ k * f' (K.pt (K.cd x)) - c.s ^ k * f'' (K.pt (K.cd x)) = 0 := e
  rw [(K.bij.2 x hx).2.1] at e
  exact mul_left_cancel₀ (pow_ne_zero k c.ok.2.2.2.1) (sub_eq_zero.1 e)
theorem w856074 {κ : Type} {j : ℕ} {θ θ' : w295602 D.n ℝ → κ → ℂ} {P : MvPolynomial κ ℂ} (h : K.w031389 c k θ θ') (p : P.IsHomogeneous j) :
    K.J c (k * j) (fun y => MvPolynomial.eval (θ y) P) fun y => MvPolynomial.eval (θ' y) (P.map (c.σ : ℂ →+* ℂ)) := by
  obtain ⟨S, m, o⟩ := ring K c
  have e : ∀ (θ : w295602 D.n ℝ → κ → ℂ) (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (K.hat (k * j) fun y => MvPolynomial.eval (θ y) P) =
      fun q => MvPolynomial.eval (fun i => K.hat k (θ · i) q) P := fun θ P p => funext fun q =>
    (congrArg (· * _) (pow_mul _ _ _)).trans (hom p _ _)
  rw [w151962.J, e θ P p, e θ' _ (p.map _), ← m]
  clear p
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.map_C, MvPolynomial.eval_C]; exact o a
  | add P Q a b => simp only [map_add]; exact add_mem a b
  | mul_X P i a => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]; exact mul_mem a ((m _ _).2 (h i))

variable (w109143 : w781405) (ch : w722121)
include w109143 ch
omit K in
theorem w662347 : w737117 ((D.v132842 c.y).map c.σ) (D.v132842 c.y') c.h := by
  obtain ⟨hy, hy', a, -, e⟩ := c.ok
  have p : (D.v132842 c.y).map c.σ * (D.v132842 c.y).map c.σ = (D.v132842 c.y).map c.σ := by rw [← v182749, w529629 hy]
  have q := w529629 hy'
  rw [mul_assoc] at e
  have t : ∀ y ∈ D.X, (D.v132842 y).trace = (D.v132842 D.y₀).trace := fun y h => by
    have := w476725 (M := 1) (w171605 ch w109143 h) (by rw [one_mul, w529629 w350410])
    rwa [mul_one, mul_nonsing_inv _ (w171605 ch w109143 h).u, mul_one, mul_one] at this
  have t' : ((D.v132842 c.y).map c.σ).trace = (D.v132842 c.y').trace := by
    obtain ⟨m, hm, -⟩ := v252668 (w529629 hy)
    rw [t _ hy', ← t _ hy, hm, ← map_natCast c.σ, ← hm]
    exact (map_sum c.σ _ _).symm
  generalize (D.v132842 c.y).map c.σ = P at *
  generalize D.v132842 c.y' = Q at *
  obtain ⟨m, h1, h2⟩ := v252668 (A := Q - c.h * (P * (c.h⁻¹ * Q))) (by
    have e' : ∀ X, Q * (c.h * (P * X)) = c.h * (P * X) := fun X => by rw [← mul_assoc c.h, ← mul_assoc, e]
    simp only [mul_sub, sub_mul, mul_assoc, q, e', nonsing_inv_mul_cancel_left _ _ a.1, w964983.P.w433438 p, sub_self, sub_zero])
  rw [trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, e, trace_mul_comm,
    nonsing_inv_mul_cancel_left _ _ a.1, t', sub_self] at h1
  exact ⟨a.1, p, q, e, (nonsing_inv_mul_cancel_left _ _ a.1).symm.trans
    (congrArg (c.h⁻¹ * ·) (sub_eq_zero.1 (h2 (Nat.cast_eq_zero.1 h1.symm))).symm)⟩
omit c in
theorem v795964 (hy : y ∈ D.X) : D.v132842 y * (E D y * K.B.map star) = E D y * K.B.map star ∧
    E D y * K.B.map star * (K.A.map star * D.v132842 y) = D.v132842 y ∧ K.A.map star * (E D y * K.B.map star) = 1 := by
  obtain ⟨p, q⟩ := w908218 K
  have b : D.v132842 D.y₀ * K.B.map star = K.B.map star := by rw [p, Matrix.mul_assoc, q, Matrix.mul_one]
  have a : K.A.map star * D.v132842 D.y₀ = K.A.map star := by rw [p, ← Matrix.mul_assoc, q, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← b, ← Matrix.mul_assoc (E D y), ← Matrix.mul_assoc, (w171605 ch w109143 hy).a]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.B.map star), ← p, w964983.P.w837989 ch w109143 hy,
      mul_nonsing_inv_cancel_left _ _ (w171605 ch w109143 hy).u]
  · rw [← a, Matrix.mul_assoc, ← Matrix.mul_assoc (D.v132842 _), (w667821 ch w109143 hy).2.2, b, q]
theorem v761929 : c.h * (E D c.y * K.B.map star).map c.σ =
    E D c.y' * K.B.map star * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ) := by
  rw [← (v795964 K w109143 ch c.ok.1).1, v182749 _ (D.v132842 _), Matrix.mul_assoc _ c.h, ← Matrix.mul_assoc c.h, ← (w662347 c w109143 ch).a,
    Matrix.mul_assoc (D.v132842 _), ← Matrix.mul_assoc (K.A.map star), ← Matrix.mul_assoc (_ * K.B.map star),
    (v795964 K w109143 ch c.ok.2.1).2.1]
theorem v261239 : ∃ d : w773707 D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ d.h = c.h⁻¹.map c.σ.symm ∧
    c.σ (K.lam d) * K.lam c = 1 ∧ (∀ k f f', K.J c k f f' ↔ K.J d k f' f) ∧ (∀ x, d.τ (c.τ x) = x) ∧ ∀ x, c.τ (d.τ x) = x := by
  obtain ⟨hy, hy', a, s, -⟩ := c.ok
  let d : w773707 D := ⟨c.σ.symm, c.y', c.y, c.h⁻¹.map c.σ.symm, c.σ.symm c.s⁻¹, hy', hy,
    w468587 (c.σ.symm : ℂ →+* ℂ) (v449048 a (mul_nonsing_inv _ a.1)), (map_ne_zero _).2 (inv_ne_zero s), by
      have := congrArg (·.map c.σ.symm) (w662347 c w109143 ch).b
      simp only [v182749] at this
      rwa [show ((D.v132842 c.y).map c.σ).map c.σ.symm = D.v132842 c.y from w961677 c.σ.symm _, ← mul_assoc] at this⟩
  have t1 : ∀ x, d.τ (c.τ x) = x := fun x => Prod.ext (c.σ.symm_apply_apply _) ((w645757 _ _ _).symm.trans (by
    show _ ∘ (c.h⁻¹ *ᵥ c.h *ᵥ _) = _
    rw [mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
    exact funext fun i => c.σ.symm_apply_apply _))
  have t2 : ∀ x, c.τ (d.τ x) = x := fun x => Prod.ext (c.σ.apply_symm_apply _) (by
    show c.h *ᵥ (c.σ ∘ (c.h⁻¹.map c.σ.symm *ᵥ _)) = _
    rw [w645757, w961677, mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec]
    exact funext fun i => c.σ.apply_symm_apply _)
  refine ⟨d, rfl, rfl, rfl, rfl, ?_, fun k f f' => ?_, t1, t2⟩
  · show c.σ (c.σ.symm c.s⁻¹ * (K.A.map star * c.h⁻¹.map c.σ.symm * (E D c.y' * K.B.map star).map c.σ.symm).det) *
      (c.s * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ).det) = 1
    rw [map_mul, c.σ.apply_symm_apply, mul_mul_mul_comm, inv_mul_cancel₀ s, one_mul, c.σ.map_det, ← det_mul,
      RingEquiv.mapMatrix_apply, v182749, v182749, w961677, w961677, Matrix.mul_assoc, ← v761929 K c w109143 ch, Matrix.mul_assoc,
      ← Matrix.mul_assoc c.h⁻¹, nonsing_inv_mul _ a.1, Matrix.one_mul, ← v182749, (v795964 K w109143 ch hy).2.2, w066042, det_one]
  rw [w756365, w756365]
  refine ⟨fun ⟨p, q, h⟩ => ⟨q, p, fun w => c.σ.injective ?_⟩, fun ⟨q, p, h⟩ => ⟨p, q, fun w => ?_⟩⟩
  · show c.σ (c.σ.symm _) = c.σ (c.σ.symm c.s⁻¹ ^ k * w403562 K _ k f c.y)
    rw [map_mul, map_pow, h, c.σ.apply_symm_apply, c.σ.apply_symm_apply, List.map_map, List.map_id'' (f := c.τ ∘ d.τ) t2, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ s, one_pow, one_mul]
  · have : c.σ (c.σ.symm (w403562 K _ k f' c.y')) = c.σ (c.σ.symm c.s⁻¹ ^ k * w403562 K _ k f c.y) := congrArg c.σ (h (w.map c.τ))
    rw [map_mul, map_pow, c.σ.apply_symm_apply, c.σ.apply_symm_apply, List.map_map, List.map_id'' (f := d.τ ∘ c.τ) t1] at this
    rw [this, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ s, one_pow, one_mul]
theorem w641648 (d : w773707 D) (e : d.y = c.y') : ∃ e : w773707 D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧
    e.h = d.h * c.h.map d.σ ∧ e.s = d.σ c.s * d.s ∧ K.lam e = d.σ (K.lam c) * K.lam d ∧
    ∀ k f f' f'', K.J c k f f' → K.J d k f' f'' → K.J e k f f'' := by
  refine ⟨⟨c.σ.trans d.σ, c.y, d.y', d.h * c.h.map d.σ, d.σ c.s * d.s, c.ok.1, d.ok.2.1,
    w165106 d.ok.2.2.1 (w468587 (d.σ : ℂ →+* ℂ) c.ok.2.2.1), mul_ne_zero ((map_ne_zero _).2 c.ok.2.2.2.1) d.ok.2.2.2.1, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, ?_, fun k f f' f'' => ?_⟩
  · show _ * ((D.v132842 c.y).map c.σ).map d.σ = _ * ((D.v132842 c.y).map c.σ).map d.σ
    rw [mul_assoc, mul_assoc, ← v182749, ← (w662347 c w109143 ch).a, v182749 _ (D.v132842 _), ← e, ← mul_assoc d.h, ← mul_assoc, (w662347 d w109143 ch).a]
  · show d.σ c.s * d.s * (K.A.map star * (d.h * c.h.map d.σ) * ((E D c.y * K.B.map star).map c.σ).map d.σ).det =
      d.σ (c.s * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ).det) *
        (d.s * (K.A.map star * d.h * (E D d.y * K.B.map star).map d.σ).det)
    rw [map_mul, mul_mul_mul_comm, d.σ.map_det, mul_comm (det _), ← det_mul, RingEquiv.mapMatrix_apply,
      Matrix.mul_assoc (_ * d.h), ← v182749, e, ← v761929 K c w109143 ch, v182749 _ c.h]
    simp only [Matrix.mul_assoc]
  · rw [w756365, w756365, w756365]
    refine fun ⟨p, _, h⟩ ⟨_, q, h'⟩ => ⟨p, q, fun w => ?_⟩
    rw [e] at h'
    show d.σ (c.σ (w403562 K w k f c.y)) = (d.σ c.s * d.s) ^ k * w403562 K _ k f'' d.y'
    rw [h, map_mul, map_pow, h', List.map_map, mul_pow, mul_assoc]
    congr 4
    exact funext fun x => Prod.ext rfl ((congrArg (d.h *ᵥ ·) (w645757 _ _ _)).trans (mulVec_mulVec _ _ _))
theorem w658806 (w557745 : N.w943397) (e : c.σ = .refl ℂ) : w165337 D c.h c.y c.y' ∧
    ∀ k f', w608761 D f' c.y' → K.J c k (K.lam c ^ k • w367446 D c.h k f') f' := by
  have m := w662347 c w109143 ch
  obtain ⟨σ, y, y', G, s, hy, hy', a, s0, o⟩ := c
  obtain rfl : σ = .refl ℂ := e
  obtain ⟨d1, d2⟩ : D.pm y * G⁻¹ * D.pm y' = D.pm y * G⁻¹ ∧ D.pm y' * G * D.pm y = D.pm y' * G := w543663 (RingHom.id ℂ) a m
  have q : N.w019269.w693447 (ad D.L ℂ (G *ᵥ v337716 y)) = G * D.pm y * G⁻¹ :=
    (mul_nonsing_inv_cancel_right G _ a.1).symm.trans (congrArg (· * G⁻¹) (N.w019269.w812872 (a.2 _).symm))
  have t : w165337 D G y y' := ⟨hy', N.w019269.w984045 (N.w019269.w392085 (N.w019269.w778835 hy') (by
    rw [q, mul_assoc G, mul_assoc G]
    exact congrArg _ d1) (by
      rw [q, ← mul_assoc, ← mul_assoc]
      exact (congrArg (· * G⁻¹) d2).trans (mul_nonsing_inv_cancel_right G _ a.1)))⟩
  refine ⟨t, fun k f' h => ?_⟩
  have C := w040329 w109143 ch w557745 D K G a
  rw [w756365]
  refine ⟨w498388 ((C y hy y' t).2.2.2 k f' h).1 _, h, fun w => (w238930 K hy ((C y hy y' t).2.2.2 k f' h).1 _ w).trans ?_⟩
  have n := w399002 ch w109143 hy a t
  have := (w524691 (V := K.V) (σ := .refl ℂ) (τ := fun x => (x.1, G *ᵥ x.2)) (p := (1, K.cd y)) (p' := ((D.w825404 G y)⁻¹, K.cd y'))
    {b | ∃ u, w608761 D u y' ∧ b = (K.hat k (w367446 D G k u), K.hat k u)} (by
      rintro _ ⟨u, hu, rfl⟩
      have h1 := ((C y hy y' t).2.2.2 k u hu).1
      have h2 := w525582 K (k := k) hy' hu (D.w825404 G y)⁻¹
      refine ⟨w151830 K hy h1 _, w151830 K hy' hu _, ?_, fun x => ⟨_, Subring.subset_closure ⟨_, w652194 K hy' (inv_ne_zero n)
        ((w226948 (w502328 K) (w151830 K hy' hu _)).congr (h2 (x.1, G *ᵥ x.2))), rfl⟩,
          (w525582 K hy h1 _ x).trans (w603496 K hy ?_ _), h2 _⟩⟩
      · show 1 ^ k * w367446 D G k u (K.pt (K.cd y)) = _ ^ k * u (K.pt (K.cd y'))
        rw [(K.bij.2 y hy).2.1, (K.bij.2 y' hy').2.1, w367446, (C y hy y' t).1, one_pow, one_mul, inv_pow, div_eq_inv_mul]
      · obtain ⟨φ, hu⟩ := hu
        filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually ((C y hy y' t).2.1 _ (v208099.w305471 ch hu hy')),
          self_mem_nhdsWithin] with z r hz
        rw [Pi.add_apply, ((C z hz _ (r a).1).2.2.2 k u ⟨φ, (r a).2.2⟩).2]
        simp only [w367446, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc])
    _ (Subring.subset_closure ⟨f', h, rfl⟩)).2.2 w
  refine (congrArg₂ (· ^ k * ·) (congrArg (s * ·) ((congrArg det (Matrix.mul_assoc _ _ _).symm).trans (w434881 K G y).symm))
    (this.trans (v563462 K hy' h _ _))).trans ?_
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel_right₀ n]
  rfl

omit K c in
theorem w696144 (w557745 : N.w943397) : w410158 := fun D K c => by
  obtain ⟨d, d1, d2, d3, w485701, w531433, w644158, t1, t2⟩ := v261239 K c w109143 ch
  have sc : Function.Surjective c.τ := fun x => ⟨_, t2 x⟩
  refine ⟨right_ne_zero_of_mul_eq_one w531433, ⟨Function.LeftInverse.injective t1, sc⟩,
    v537254 (c.σ : ℂ →+* ℂ) c.ok.1 c.ok.2.2.1 (w662347 c w109143 ch), fun k f f' h => ?_, fun _ _ _ _ _ _ => w856074 K c, fun t n => ?_,
    ⟨d, d1, d2, d3, w485701, w531433, w644158⟩, w641648 K c w109143 ch, fun e => ?_, fun G a y hy y' t => ?_⟩
  · obtain ⟨S, m, o⟩ := ring K c
    refine ⟨((w756365 K c).1 h).1, ((w756365 K c).1 h).2.1, ?_, fun _ => w898265 K c sc h, fun l g g' a h' => ⟨?_, ?_⟩⟩
    · have : c.σ (1 ^ k * f (K.pt (K.cd c.y))) = c.s ^ k * f' (K.pt (K.cd c.y')) := h.2.2 []
      rwa [(K.bij.2 _ c.ok.1).2.1, (K.bij.2 _ c.ok.2.1).2.1, one_pow, one_mul] at this
    · have e : ∀ f g : w585939 D, K.hat (k + l) (f * g) = K.hat k f * K.hat l g := fun f g => funext fun q =>
        (congrArg (· * _) (pow_add _ _ _)).trans (mul_mul_mul_comm _ _ _ _)
      rw [w151962.J, e, e]
      exact (m _ _).1 (mul_mem ((m _ _).2 h) ((m _ _).2 h'))
    · rintro rfl
      have e : ∀ (a : ℂ) (f g : w585939 D), K.hat k (a • f + g) = (fun _ => a) * K.hat k f + K.hat k g := fun a f g =>
        funext fun q => (mul_add _ _ _).trans (congrArg (· + _) (mul_left_comm _ _ _))
      rw [w151962.J, e, e]
      exact (m _ _).1 (add_mem (mul_mem (o a) ((m _ _).2 h)) ((m _ _).2 h'))
  · refine ⟨⟨c.σ, c.y, c.y', c.h, c.s * t, c.ok.1, c.ok.2.1, c.ok.2.2.1, mul_ne_zero c.ok.2.2.2.1 n, c.ok.2.2.2.2⟩,
      rfl, rfl, rfl, rfl, rfl, fun k f f' => ?_⟩
    have e : ∀ (h : w608761 D f' c.y') w, (c.s * t) ^ k * w403562 K w k f' c.y' = c.s ^ k * w403562 K w k (t ^ k • f') c.y' :=
      fun h w => by rw [w238930 K c.ok.2.1 h, mul_pow, mul_assoc]
    rw [w756365, w756365]
    refine ⟨fun ⟨p, q, h⟩ => ⟨p, w498388 q _, fun w => (h w).trans (e q _)⟩, fun ⟨p, q, h⟩ => ?_⟩
    have q' := w498388 q (t ^ k)⁻¹
    rw [inv_smul_smul₀ (pow_ne_zero k n)] at q'
    exact ⟨p, q', fun w => (h w).trans (e q' _).symm⟩
  · obtain ⟨t, h⟩ := w658806 K c w109143 ch w557745 e
    refine ⟨t, fun k f f' => ⟨fun j => ?_, fun ⟨p, q⟩ => w626627.congr (h k f' p) (w603496 K c.ok.1 q.symm _) .rfl⟩⟩
    have p := ((w756365 K c).1 j).2.1
    exact ⟨p, d3 ▸ (w898265 K d (fun x => ⟨_, t1 x⟩) ((w644158 _ _ _).1 j)).1 ((w644158 _ _ _).1 (h k f' p))⟩
  · have n := w399002 ch w109143 hy a t
    exact ⟨⟨.refl ℂ, y, y', G, (D.w825404 G y)⁻¹, hy, t.1, a, inv_ne_zero n, (mul_assoc _ _ _).trans (w964983.P.v481252 hy a t).a⟩,
      rfl, rfl, rfl, rfl, (congrArg (_ * ·) ((congrArg det (Matrix.mul_assoc _ _ _).symm).trans (w434881 K G y).symm)).trans
        (inv_mul_cancel₀ n)⟩

end w581521.w240050.w298079
