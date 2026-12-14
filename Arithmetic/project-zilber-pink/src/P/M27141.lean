import P.M23627
import P.M95504
import P.M32929
import P.M69060

set_option autoImplicit false
noncomputable section
namespace w581521
open Matrix Complex MvPolynomial
open w810138 (w478944 w143928 w890648 w536605 ex)
namespace w035694
open w581521.w747705 Filter Topology
variable {D : w063846} {x y : w295602 D.n ℝ} {ξ v : w295602 D.n ℂ} {a : ℂ}

theorem w015179 (h : w654877 y a v) : D.v132842 y *ᵥ v = -((2 : ℂ)⁻¹ * (I * a + a * a)) • v := by
  rw [w063846.v132842, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_smul, h]
  module
theorem w617225 (h : w654877 y I v) : D.v132842 y *ᵥ v = v := by
  rw [w015179 h, I_mul_I]; module
theorem w115063 (hy : y ∈ D.X) (h : D.pm y *ᵥ ξ = ξ) : w654877 y (-I) ξ := h ▸ w061928 hy ξ
theorem w762417 (h : w654877 y (-I) ξ) (w573381 : w654877 y I v) : D.v132842 y *ᵥ D.e2 ξ *ᵥ v = v ∧
    (1 - D.v132842 y - D.pm y) *ᵥ D.e2 ξ *ᵥ v = ad D.L ℂ ξ *ᵥ v := by
  have h1 := h.w059037 w573381
  have h2 := h.w059037 h1
  have e : D.v132842 y + D.pm y = -(D.w046811 y * D.w046811 y) := by rw [w063846.v132842, w063846.pm, sq]; module
  rw [neg_add_cancel] at h1 h2
  rw [add_zero] at h2
  constructor
  · rw [w003624, mulVec_add, mulVec_add, mulVec_smul, w617225 w573381, w015179 h1, w015179 h2]; simp
  · rw [sub_sub, e, sub_neg_eq_add, add_mulVec, one_mulVec, ← mulVec_mulVec, w003624]
    unfold w654877 at w573381 h1 h2
    simp only [mulVec_add, mulVec_smul, w573381, h1, h2, smul_smul, mul_assoc, neg_mul_neg, I_mul_I, zero_smul, mulVec_zero]
    module
theorem inj (hy : y ∈ D.X) (h : D.pm y *ᵥ ξ = ξ) (z : ∀ v, w654877 y I v → ad D.L ℂ ξ *ᵥ v = 0) : ξ = 0 := by
  have w := w115063 hy h
  refine eq_zero_of_mulVec_eq_zero (L.w084195 (R := ℂ) D.mem) (dotProduct_eq_zero _ fun u => ?_)
  have k : ∀ u, (D.w046811 y *ᵥ u) ⬝ᵥ w825663 D.L ℂ *ᵥ ξ = I * (u ⬝ᵥ w825663 D.L ℂ *ᵥ ξ) := fun u => by
    rw [w063846.w046811, L.w519622, show ad D.L ℂ (v337716 y) *ᵥ ξ = -I • ξ from w, mulVec_smul, dotProduct_smul]; simp
  have a1 : (D.v132842 y *ᵥ u) ⬝ᵥ w825663 D.L ℂ *ᵥ ξ = u ⬝ᵥ w825663 D.L ℂ *ᵥ ξ := by
    rw [w063846.v132842, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, neg_dotProduct, smul_dotProduct,
      add_dotProduct, smul_dotProduct, k (D.w046811 y *ᵥ u), k u]
    simp only [smul_eq_mul]
    linear_combination (-(u ⬝ᵥ w825663 D.L ℂ *ᵥ ξ)) * I_mul_I
  have a2 := k (D.v132842 y *ᵥ u)
  rw [a1, w063846.w046811, L.w605519, neg_dotProduct, L.w519622, neg_neg, L.w605519, z _ (w624273 hy u), neg_zero, mulVec_zero,
    dotProduct_zero] at a2
  rw [dotProduct_comm]
  exact (mul_eq_zero.1 a2.symm).resolve_left I_ne_zero
theorem v233583 (w109143 : N.w781405) (hx : x ∈ D.X) (h : D.pm x *ᵥ ξ = ξ) (t : D.w062698 ξ x y) :
    (∀ v, w654877 x I v → w654877 y I (D.e2 ξ *ᵥ v)) ∧ ∀ u, w654877 y I u → w654877 x I (D.e2 (-ξ) *ᵥ u) := by
  have w := w115063 hx h
  have ww : w654877 y I (v337716 y - D.e2 ξ *ᵥ v337716 x) := t.2 ▸ w624273 t.1 _
  have c : D.e2 ξ * D.w046811 x = (D.w046811 y - ad D.L ℂ (v337716 y - D.e2 ξ *ᵥ v337716 x)) * D.e2 ξ := by
    rw [w550753, w063846.w046811, w063846.w046811, sub_sub_cancel]
    exact ((w109143 D).1 ξ (((w109143 D).2.2 x hx).2.1 ξ h)).2 _
  refine ⟨fun v w573381 => ?_, fun u hu => ?_⟩
  · refine v783488.w851393.w456038 (E := (D.w046811 y).mulVecLin) (W := (ad D.L ℂ (v337716 y - D.e2 ξ *ᵥ v337716 x)).mulVecLin) I_mul_I
      (fun u => ?_) (fun u => ?_) ?_ <;> simp only [mulVecLin_apply]
    · rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, w778835 t.1, neg_mulVec]
    · rw [mulVec_mulVec, ww.shift, add_mulVec, smul_mulVec, mulVec_mulVec]
    · rw [← mulVec_smul, ← show D.w046811 x *ᵥ v = I • v from w573381, mulVec_mulVec v (D.e2 ξ), c, ← mulVec_mulVec, sub_mulVec,
        sub_sub_cancel]
  · have z := w654877.v665726 t.1 2 (ww.w059037 hu) (by push_cast; ring) (by norm_num)
    have : D.w046811 x * D.e2 (-ξ) = D.e2 (-ξ) * (D.w046811 y - ad D.L ℂ (v337716 y - D.e2 ξ *ᵥ v337716 x)) := by
      rw [← one_mul (D.w046811 x), ← (w116488 hx w).1, mul_assoc _ (D.e2 ξ), c, mul_assoc, mul_assoc, (w116488 hx w).2, mul_one]
    rw [w654877, mulVec_mulVec, this, ← mulVec_mulVec, sub_mulVec, z, sub_zero, hu, mulVec_smul]
theorem w639949 {Q : w427199 D.n ℂ} (hy : y ∈ D.X) (h : (1 - D.v132842 y) * Q = 0) (u : w295602 D.n ℂ) : w654877 y I (Q *ᵥ u) := by
  rw [sub_mul, one_mul, sub_eq_zero] at h
  rw [h, ← mulVec_mulVec]; exact w624273 hy _
theorem w559466 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → w295602 D.n ℂ} {p : E} (h : AnalyticAt ℂ f p)
    (i j : Fin D.n) : AnalyticAt ℂ (fun q => D.e2 (f q) i j) p := by
  have k : ∀ i j, AnalyticAt ℂ (fun q => ad D.L ℂ (f q) i j) p := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_pi_iff.1 h l).mul analyticAt_const
  simp only [w063846.e2, sq, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  exact (analyticAt_const.add (k i j)).add (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun l _ => (k i l).mul (k l j)))
theorem w237247 (D : w063846) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem w341602 (ch : N.w722121) (w109143 : N.w781405) (w557745 : N.w943397) (c : v783488.w122178 D) (hx : x ∈ D.X) {v : Fin c.N → ℂ} (w573381 : v ∈ c.Ω) :
    AnalyticAt ℂ (fun v => D.co x (c.pt v)) v := by
  have h0 := w237247 D
  have pm : ∀ u, D.pm D.y₀ *ᵥ c.B *ᵥ u = c.B *ᵥ u := fun u => by rw [mulVec_mulVec, c.op.2.2.2.2]
  have w156992 : ∀ u, N.v298013 D (D.e2 (c.B *ᵥ u)) := fun u => (w109143 D).1 _ (((w109143 D).2.2 _ h0).2.1 _ (pm u))
  have tr : ∀ u ∈ c.Ω, N.w165337 D (D.e2 (c.B *ᵥ u)) D.y₀ (c.pt u) := fun u h => by
    have := ((((ch D).1 _ h0).2 _ (c.bij.1 u h).1).2.1)
    rwa [← (c.bij.2 _ (c.bij.1 u h).1).2.2, (c.bij.1 u h).2] at this
  obtain ⟨Φ, a, -, e⟩ := w557745 D x hx _ (c.bij.1 v w573381).1
  have g : AnalyticAt ℂ (fun u i j => D.e2 (c.B *ᵥ (u - v)) i j) v := analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j =>
    w559466 (((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt _).comp (analyticAt_id.sub analyticAt_const)) i j
  have g1 : (fun i j => D.e2 (c.B *ᵥ (v - v)) i j) = (1 : w427199 D.n ℂ) := by
    rw [sub_self, mulVec_zero, w063846.e2, w128633]; simp
  have w130284 := g.continuousAt.tendsto
  rw [g1] at w130284
  refine (a.comp_of_eq g g1).congr ?_
  filter_upwards [w130284.eventually (e _ univ_mem), c.op.1.mem_nhds w573381] with u h hu
  obtain ⟨z, -, t, r⟩ := h (w156992 _)
  have t' := ((((w109143 D).2.2 _ h0).2.2.2 _ _ (w156992 v) (tr v w573381)).2.1 _ z (w156992 (u - v))).1 t
  rw [← w633736 h0 (w115063 h0 (pm _)) (w115063 h0 (pm _)), ← mulVec_add, sub_add_cancel] at t'
  rw [← (((w109143 D).2.2 _ h0).2.2.2 _ _ (w156992 u) (tr u hu)).1 z t']
  exact r.symm

theorem w333150 (w924829 : F.w311857) (ch : N.w722121) (w109143 : N.w781405) (w557745 : N.w943397) : G.w939118 := by
  intro D c U x o
  obtain ⟨-, -, -, -, -, li, fr, -⟩ := w924829 D U x o
  have b := Module.finBasisOfFinrankEq ℂ _ fr
  obtain ⟨π, hπ⟩ := (D.slice U x).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have pm : ∀ s : D.slice U x, D.pm x *ᵥ s.1 = s.1 := fun s => by
    obtain ⟨u, hu⟩ := s.2.2
    have w : w654877 x (-I) s.1 := hu ▸ w061928 o.1 u
    rw [w063846.pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w, mulVec_smul, w, smul_smul, smul_smul,
      neg_mul_neg, mul_neg, I_mul_I]
    module
  let q : Option (Fin (D.w457948 U x)) × Option (Fin (D.w457948 U x)) → w427199 D.n ℂ := fun a => a.1.elim (a.2.elim (D.v132842 x) fun _ => 0)
    fun i => a.2.elim (ad D.L ℂ (b i) * D.v132842 x) fun j => (2 : ℂ)⁻¹ • (ad D.L ℂ (b i) * ad D.L ℂ (b j) * D.v132842 x)
  have eq : ∀ z, G.w914363 q z = D.e2 (b.equivFun.symm z).1 * D.v132842 x := fun z => by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, w063846.e2, L.w963047, sq, Finset.sum_mul_sum]
    simp only [G.w914363, q, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, one_mul, mul_one, one_smul, smul_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, Submodule.coe_smul, w758509, smul_mul_smul_comm, add_mul,
      Finset.sum_mul, Finset.smul_sum, add_assoc]
    simp only [smul_mul_assoc, smul_smul, mul_comm (2 : ℂ)⁻¹, zero_add]
  refine ⟨q, fun v => b.equivFun (π (D.co x (c.pt v))), fun v => D.e2 (-D.co x (c.pt v)), fun y hy z h => ?_,
    fun v w573381 => ⟨((LinearMap.toContinuousLinearMap (b.equivFun.toLinearMap ∘ₗ π)).analyticAt _).comp (w341602 ch w109143 w557745 c o.1 w573381),
      w559466 (w341602 ch w109143 w557745 c o.1 w573381).neg, fun h => ?_⟩⟩
  · obtain ⟨p, t, -⟩ := ((ch D).1 x o.1).2 y hy
    rw [eq] at h
    generalize b.equivFun.symm z = s at h
    have p2 : D.pm x *ᵥ (-D.co x y + s.1) = -D.co x y + s.1 := by rw [mulVec_add, mulVec_neg, p, pm]
    have := inj o.1 p2 fun v w573381 => by
      have k := (v233583 w109143 o.1 p t).2 _ (w639949 hy h.1 v)
      rw [← mulVec_mulVec, w617225 w573381, mulVec_mulVec, ← w633736 o.1 (w115063 o.1 p).v480196 (w115063 o.1 (pm s))] at k
      rw [← (w762417 (w115063 o.1 p2) w573381).2, sub_mulVec, sub_mulVec, one_mulVec, w617225 k, k.pm rfl, sub_self, sub_zero]
    rw [li y hy, neg_add_eq_zero.1 this]; exact s.2
  · have hy := h.1
    obtain ⟨p, t, -⟩ := ((ch D).1 x o.1).2 _ hy
    have e : (π (D.co x (c.pt v))).1 = D.co x (c.pt v) :=
      congrArg Subtype.val (LinearMap.congr_fun hπ ⟨_, (li _ hy).1 h⟩)
    rw [eq, LinearEquiv.symm_apply_apply, e]
    refine ⟨ext_iff_mulVec.2 fun u => ?_, ext_iff_mulVec.2 fun u => ?_⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, w617225 ((v233583 w109143 o.1 p t).1 _ (w624273 o.1 u)), sub_self,
        zero_mulVec]
    · rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w617225 ((v233583 w109143 o.1 p t).2 _ (w624273 hy u)), mulVec_mulVec,
        (w116488 o.1 (w115063 o.1 p)).2, one_mulVec]

theorem w005594 {n : ℕ} (f : w427199 n ℂ →ₗ[ℂ] ℂ) (a : ℂ) : ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ Q : w427199 n ℂ, eval (fun r => Q r.1 r.2) p = f Q + a :=
  ⟨∑ r, MvPolynomial.X r * C (f (Matrix.single r.1 r.2 1)) + C a, fun Q => by
    conv_rhs => rw [Matrix.matrix_eq_sum_single Q]
    simp only [map_add, map_sum, map_mul, eval_X, eval_C, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]⟩
theorem w043879 (tb : w810138.w240694) (ch : N.w722121) (w109143 : N.w781405) : G.w016293 := by
  intro D y Q a ar ho cl rk
  have h0 := w237247 D
  have z0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have k := fun t ht => ((ch D).1 _ h0).2 _ (ar.2.1 t ht)
  let T : w427199 D.n ℂ → w295602 D.n ℂ →ₗ[ℂ] w427199 D.n ℂ × w295602 D.n ℂ := fun A =>
    (LinearMap.mulRight ℂ (D.v132842 D.y₀ * A) ∘ₗ w447472 D.L ℂ).prod (1 - D.pm D.y₀).mulVecLin
  obtain ⟨S, hS⟩ := (T (Q 0)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ξ h => by
    have a1 : ad D.L ℂ ξ * (D.v132842 D.y₀ * Q 0) = 0 := congrArg Prod.fst h
    have a2 : (1 - D.pm D.y₀) *ᵥ ξ = 0 := congrArg Prod.snd h
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at a2
    obtain ⟨-, u, hu⟩ := cl 0 z0
    refine inj h0 a2.symm fun v w573381 => ?_
    rw [← (w762417 (w115063 h0 (k 0 z0).1) w573381).1, ← w617225 ((v233583 w109143 h0 (k 0 z0).1 (k 0 z0).2.1).1 v w573381), ← hu,
      ← mulVec_mulVec, mulVec_mulVec _ (D.v132842 D.y₀), mulVec_mulVec _ (ad D.L ℂ ξ), a1, zero_mulVec])
  choose M hM using fun i j => w005594 (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (ad D.L ℂ (Pi.single j 1) * D.v132842 D.y₀)) (S (0, (1 - D.pm D.y₀) *ᵥ Pi.single j 1) i)
  choose r hr using fun i => w005594 (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (1 - D.v132842 D.y₀ - D.pm D.y₀)) 0
  have w717726 : ∀ t, (eval (w536605 Q t)).mapMatrix (Matrix.of M) = LinearMap.toMatrix' (S ∘ₗ T (Q t)) := fun t => by
    ext i j
    refine (hM i j (Q t)).trans ?_
    change S (_ * Q t, 0) i + _ = _
    rw [← Pi.add_apply (S _), ← map_add, Prod.mk_add_mk, add_zero, zero_add, mul_assoc, LinearMap.toMatrix'_apply]
    rfl
  refine (tb _ _ a _ _ ho ar.1 rk).2 fun j => ⟨Polynomial.C (Matrix.of M).det * Polynomial.X -
    Polynomial.C (((Matrix.of M).adjugate *ᵥ r) j), ⟨0, z0, fun e => ?_⟩, fun t ht => ?_⟩
  · have := congrArg (fun p => p.coeff 1) e
    simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      Polynomial.coeff_C_ne_zero one_ne_zero, mul_one, sub_zero, Polynomial.coeff_zero] at this
    rw [RingHom.map_det, w717726, hS, LinearMap.toMatrix'_id, det_one] at this
    exact one_ne_zero this
  · have w := w115063 h0 (k t ht).1
    have e1 : T (Q t) (D.co D.y₀ (y t)) = ((1 - D.v132842 D.y₀ - D.pm D.y₀) * Q t, 0) := by
      refine Prod.ext (ext_iff_mulVec.2 fun u => ?_) ?_
      · have := w762417 w ((v233583 w109143 h0 (k t ht).1 (k t ht).2.1).2 _ (w639949 (ar.2.1 t ht) (cl t ht).1 u))
        rw [mulVec_mulVec _ (D.e2 _), (w116488 h0 w).2, one_mulVec] at this
        change (ad D.L ℂ _ * (_ * _)) *ᵥ u = _
        rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this.1, this.2]
      · change (1 - D.pm D.y₀) *ᵥ _ = 0
        rw [sub_mulVec, one_mulVec, (k t ht).1, sub_self]
    have e2 : eval (w536605 Q t) ∘ r = (eval (w536605 Q t)).mapMatrix (Matrix.of M) *ᵥ D.co D.y₀ (y t) := by
      rw [w717726, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, e1]
      exact funext fun i => (hr i (Q t)).trans (add_zero _)
    have w694113 := (eval (w536605 Q t)).map_mulVec (Matrix.of M).adjugate r j
    rw [e2, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      ← RingHom.map_det] at w694113
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, w694113]
    exact sub_self _
end w035694

end w581521
