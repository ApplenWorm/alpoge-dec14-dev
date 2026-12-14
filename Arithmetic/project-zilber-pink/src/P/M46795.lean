import P.M26805
import P.M24906
import P.M92753

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace w581521.w240050.w232220
open Matrix Complex Filter Topology Set w765502
open w964983.P (w350410 w902096)
open w810138 (w478944)
open MvPolynomial (eval)
variable {D : w063846} {K : w151962 D} {k r j : ℕ} {θ : w295602 D.n ℝ → Fin r → ℂ} {f : w585939 D} {p q : w295602 D.n ℝ} {O U : Set (w295602 D.n ℝ)}
  {ι : Type} {𝓕 : Filter ι} {F : ι → w585939 D}

theorem w959104 (z : ℂ) : Tendsto (fun σ : ℂ ≃+* ℂ => σ z) w962180 (𝓝 z) := by
  exact tendsto_inf_right (tendsto_iInf' z tendsto_comap)
theorem w698043 (M : w427199 r ℂ) : Tendsto (fun σ : ℂ ≃+* ℂ => M.map σ) w962180 (𝓝 M) := by
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => w959104 _
theorem w744003 {q : Polynomial ℂ} (m : q.Monic) {z : ℂ} (h : q.IsRoot z) {C : ℝ} (c0 : 0 ≤ C) (b : ∀ i < q.natDegree, ‖q.coeff i‖ ≤ C) :
    ‖z‖ ≤ C + 1 := by
  lift C to NNReal using c0
  have := h.norm_lt_cauchyBound m.ne_zero
  rw [Polynomial.cauchyBound, m.leadingCoeff, nnnorm_one, div_one] at this
  exact_mod_cast this.le.trans (add_le_add (Finset.sup_le (a := C) fun i k => b i (Finset.mem_range.1 k)) le_rfl)
theorem w636601 (h : TendstoUniformlyOn F f 𝓕 O) (o : O ∈ 𝓝[D.X] q) (c : ContinuousWithinAt f D.X q) {κ : Type} {𝓖 : Filter κ}
    {a : κ → ι} {x : κ → w295602 D.n ℝ} (ha : Tendsto a 𝓖 𝓕) (hx : Tendsto x 𝓖 (𝓝[D.X] q)) :
    Tendsto (fun t => F (a t) (x t)) 𝓖 (𝓝 (f q)) := by
  exact TendstoUniformlyOn.tendsto_comp (F := fun t => F (a t)) (s := O ∩ D.X)
    (fun u hu => ha.eventually (h.mono inter_subset_left u hu)) (c.mono inter_subset_right)
    ((nhdsWithin_inter_of_mem o).symm ▸ hx)
theorem w277905 {v} (w573381 : v ∈ K.Ω) (h : w608761 D f (K.pt v)) : AnalyticAt ℂ (fun v => f (K.pt v)) v := by
  have := (Ab.w821142 K.tow122178 (K.bij.1 v w573381).1).1 h
  rwa [(K.bij.1 v w573381).2] at this
theorem w957243 (w326395 : w755344) (K : w151962 D) (o : v522024 D U) (u : IsPreconnected U) (h : ∀ x ∈ U, w608761 D f x) {C : ℝ}
    (b : ∀ᶠ i in 𝓕, ∀ x ∈ U, w608761 D (F i) x ∧ ‖F i x‖ ≤ C) (hp : p ∈ U) (m : O ∈ 𝓝[D.X] p) (t : TendstoUniformlyOn F f 𝓕 O)
    (hq : q ∈ U) {x : ι → w295602 D.n ℝ} (hx : Tendsto x 𝓕 (𝓝[D.X] q)) : Tendsto (fun i => F i (x i)) 𝓕 (𝓝 (f q)) := by
  have e : K.cd '' U = K.Ω ∩ K.pt ⁻¹' U := Subset.antisymm (image_subset_iff.2 fun y a => ⟨(K.bij.2 y (o y a).1).1,
    show K.pt _ ∈ U by rwa [(K.bij.2 y (o y a).1).2.1]⟩) fun v a => ⟨_, a.2, (K.bij.1 v a.1).2⟩
  have op : IsOpen (K.cd '' U) := isOpen_iff_mem_nhds.2 (forall_mem_image.2 fun y a => e.symm ▸ inter_mem
    (K.op.1.mem_nhds (K.bij.2 y (o y a).1).1) (Ab.w538269 K.tow122178 (o y a).1 (o y a).2))
  have w464246 : ∀ g : w585939 D, (∀ x ∈ U, w608761 D g x) → AnalyticOnNhd ℂ (fun v => g (K.pt v)) (K.cd '' U) := fun g a v m =>
    w277905 (e.le m).1 (a _ (e.le m).2)
  have := (w326395 _ _ 𝓕 _ (fun i v => F i (K.pt v)) _ C op (u.image _ (K.w464246.2.mono fun y a => (o y a).1)) (w464246 f h)
    (b.mono fun i a => ⟨w464246 _ fun y m => (a y m).1, fun v m => (a _ (e.le m).2).2⟩) _ ⟨p, hp, rfl⟩ _
    (Ab.w538269 K.tow122178 (o p hp).1 m) (t.comp _)).tendsto_comp (w464246 f h _ ⟨q, hq, rfl⟩).continuousAt.continuousWithinAt ⟨q, hq, rfl⟩
    (g := fun i => K.cd (x i)) (op.nhdsWithin_eq ⟨q, hq, rfl⟩ ▸ (K.w464246.2 q (o q hq).1).tendsto.comp hx)
  rw [(K.bij.2 q (o q hq).1).2.1] at this
  exact this.congr' ((hx.eventually self_mem_nhdsWithin).mono fun i a => congrArg _ (K.bij.2 _ a).2.1)
theorem w321856 (h : ∀ x ∈ D.X, w608761 D f x) (b : ∀ᶠ i in 𝓕, ∀ x ∈ O, w608761 D (F i) x) (t : TendstoUniformlyOn F f 𝓕 O) :
    w775528 𝓕 (Metric.ball 1 1 ×ˢ (K.Ω ∩ K.pt ⁻¹' O)) (fun i => K.hat 1 (F i)) (K.hat 1 f) := by
  have w464246 : ∀ (g : w585939 D) (a : ℂ × _), a.2 ∈ K.Ω → w608761 D g (K.pt a.2) → AnalyticAt ℂ (K.hat 1 g) a := fun g a m o =>
    (analyticAt_fst.pow 1).mul ((w277905 m o).comp analyticAt_snd)
  refine ⟨fun a m => w464246 _ a m.2.1 (h _ (K.bij.1 _ m.2.1).1), b.mono fun i e a m => w464246 _ a m.2.1 (e _ m.2.2),
    Metric.tendstoUniformlyOn_iff.2 fun ε e => (Metric.tendstoUniformlyOn_iff.1 t _ (half_pos e)).mono fun i s a m => ?_⟩
  have a1 := norm_lt_of_mem_ball m.1
  have a2 := s _ m.2.2
  rw [dist_eq_norm] at a2
  rw [norm_one] at a1
  rw [dist_eq_norm, w151962.hat, w151962.hat, ← mul_sub, norm_mul, pow_one]
  exact (mul_lt_mul'' a1 a2 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
theorem w268183 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {O : Set E} {Φ' : ι → E → Fin r → ℂ} {Φ : E → Fin r → ℂ}
    (h : ∀ a, w775528 𝓕 O (fun i x => Φ' i x a) fun x => Φ x a) : w775528 𝓕 O Φ' Φ := by
  exact ⟨fun x m => analyticAt_pi_iff.2 fun a => (h a).1 x m, (eventually_all.2 fun a => (h a).2.1).mono fun i e x m =>
    analyticAt_pi_iff.2 fun a => e a x m, Metric.tendstoUniformlyOn_iff.2 fun ε e => (eventually_all.2 fun a =>
      Metric.tendstoUniformlyOn_iff.1 (h a).2.2 ε e).mono fun i s x m => (dist_pi_lt_iff e).2 fun a => s a x m⟩
def w625294 (c : (ℂ ≃+* ℂ) → w773707 D) (q : w295602 D.n ℝ) : Prop :=
  (∀ᶠ σ in w962180, (c σ).σ = σ ∧ (c σ).y = q ∧ (c σ).y' = q ∧ (c σ).s = 1) ∧ Tendsto (fun σ => (c σ).h) w962180 (𝓝 1)

variable (cn : w964983.w731612) (w648164 : w410158) (it : w291498) (rk : w094337) (w925231 : w846882) (w583709 : w560928) (B : w053045 3 k θ)
include w648164
theorem w305471 (ch : N.w722121) (w109143 : N.w781405) (K : w151962 D) (hp : p ∈ D.X) (a : ∀ i, IsAlgebraic ℚ (p i)) (hq : q ∈ D.X) : ∃ c, w625294 c q := by
  obtain ⟨t, t', -⟩ := ((ch D).1 p hp).2 q hq
  replace t := (w109143 D).1 _ (((w109143 D).2.2 p hp).2.1 _ t)
  have c : ∀ σ : ℂ ≃+* ℂ, (∀ z, IsAlgebraic ℚ z → σ z = z) → ∃ c : w773707 D, c.σ = σ ∧ c.y = p ∧ c.y' = p ∧ c.h = 1 := fun σ h =>
    ⟨⟨σ, p, p, 1, 1, hp, hp, ⟨by simp, by simp⟩, one_ne_zero, by
      have i := h I ⟨.X ^ 2 + 1, (Polynomial.monic_X_pow_add (by simp)).ne_zero, by simp⟩
      have y : ∀ l, σ (p l) = p l := fun l => h _ (a l).algebraMap
      rw [show (D.v132842 p).map σ = D.v132842 p from Matrix.ext fun _ _ => by
        simp [w063846.v132842, w063846.w046811, ad, v337716, sq, mul_apply, Matrix.sum_apply, i, y, map_ofNat], mul_one, one_mul, w964983.P.w529629 hp]⟩,
      rfl, rfl, rfl, rfl⟩
  obtain ⟨m, m1, w066881, w894543, w258653, -⟩ := (w648164 D K (c (.refl ℂ) fun _ _ => rfl).choose).2.2.2.2.2.2.2.2.2 _ t p hp q t'
  obtain ⟨l, l1, w079641, w166225, w285968, -⟩ := (w648164 D K m).2.2.2.2.2.2.1
  have : Nonempty (w773707 D) := ⟨m⟩
  choose! e he using fun (σ : ℂ ≃+* ℂ) (h : ∀ z, IsAlgebraic ℚ z → σ z = z) => show ∃ e : w773707 D,
      (e.σ = σ ∧ e.y = q ∧ e.y' = q ∧ e.s = 1) ∧ m.h * m.h⁻¹.map σ = e.h by
    obtain ⟨c, c1, c2, w915672, w905775⟩ := c σ h
    obtain ⟨d, d1, d2, d3, w485701, -⟩ := (w648164 D K l).2.2.2.2.2.2.2.1 c (by rw [c2, w166225, w066881])
    obtain ⟨a, a1, a2, a3, w560602, -⟩ := (w648164 D K d).2.2.2.2.2.2.2.1 m (by rw [w066881, d3, w915672])
    obtain ⟨e, e1, e2, w694113, w033666, w574061, -⟩ := (w648164 D K a).2.2.2.2.2.1 _ (inv_ne_zero a.ok.2.2.2.1)
    exact ⟨e, ⟨by rw [e1, a1, d1, l1, m1, c1]; rfl, by rw [e2, a2, d2, w079641, w894543], by rw [w694113, a3, w894543],
      w574061.trans (mul_inv_cancel₀ a.ok.2.2.2.1)⟩, by rw [w033666, w560602, w485701, w285968, w905775, c1, m1, one_mul]; rfl⟩
  have g : ∀ᶠ σ in w962180, ∀ z, IsAlgebraic ℚ z → σ z = z := mem_inf_of_left (mem_principal_self _)
  exact ⟨e, g.mono fun σ h => (he σ h).1, mul_nonsing_inv _ m.ok.2.2.1.1 ▸
    ((w698043 _).const_mul m.h).congr' (g.mono fun σ h => (he σ h).2)⟩
include B
include rk in
theorem w375114 (h : w879198 D (k * j) f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ σ in w962180, ∀ x d θ' f', w588642 K k θ θ' σ x d → K.J d (k * j) f f' →
    ‖f' x‖ ≤ C * ‖θ' x‖ ^ j := by
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, w097175, e⟩ := (rk D K k _ θ B).2 Unit (fun _ => j) (fun _ => f) (fun _ => h) _ w350410
  replace e := fun s x hx => ((e s x hx).2 ()).1
  replace w097175 := w097175 ()
  generalize R () = R at e w097175
  refine ⟨∑ i ∈ Finset.range R.natDegree, ∑ m ∈ (R.coeff i).support, ‖(R.coeff i).coeff m‖ + 1 + 1, by positivity,
    ((tendsto_finsetSum (Finset.range R.natDegree) fun i _ => tendsto_finsetSum (R.coeff i).support fun m _ =>
      (w959104 ((R.coeff i).coeff m)).norm).eventually_le_const (lt_add_one _)).mono ?_⟩
  rintro _ le _ d θ' f' ⟨rfl, rfl, u⟩ v
  obtain ⟨_, b, -⟩ := B.1
  have s0 := pow_ne_zero k d.ok.2.2.2.1
  have a := fun i => ((w648164 D K d).2.2.2.1 _ _ _ (u i)).2.2.1
  have n : 0 < ‖θ' d.y'‖ := norm_pos_iff.2 fun z => b.model.ne _ d.ok.1 (funext fun i => (map_eq_zero d.σ).1
    ((a i).trans (mul_eq_zero_of_right _ (congrFun z i))))
  obtain ⟨t, ht⟩ := d.σ.surjective ((‖θ' d.y'‖⁻¹ : ℝ) / d.s ^ k)
  have := w744003 ((w097175.map _).map (d.σ : ℂ →+* ℂ)) (Polynomial.IsRoot.map (e t _ d.ok.1)) (le_trans (by positivity) le) fun i hi => by
    rw [(w097175.map _).natDegree_map, w097175.natDegree_map] at hi
    rw [Polynomial.coeff_map, Polynomial.coeff_map, MvPolynomial.eval_eq, map_sum]
    refine ((norm_sum_le_of_le _ fun m _ => ?_).trans (Finset.single_le_sum (f := fun i => ∑ m ∈ (R.coeff i).support,
      ‖d.σ ((R.coeff i).coeff m)‖) (fun _ _ => by positivity) (Finset.mem_range.2 hi))).trans le
    rw [map_mul, norm_mul, map_prod, norm_prod]
    refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => ?_)
    rw [map_pow, norm_pow, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe, ht, a, ← mul_assoc, div_mul_cancel₀ _ s0,
      norm_mul, Complex.norm_real, norm_inv, norm_norm]
    exact pow_le_one₀ (by positivity) ((inv_mul_le_one₀ n).2 (norm_le_pi_norm _ l))
  rwa [map_mul, map_pow, RingHom.coe_coe, ht, ((w648164 D K d).2.2.2.1 _ _ _ v).2.2.1, pow_mul, ← mul_assoc, ← mul_pow,
    div_mul_cancel₀ _ s0, norm_mul, norm_pow, Complex.norm_real, norm_inv, norm_norm, inv_pow,
    inv_mul_le_iff₀' (pow_pos n j)] at this
include it
theorem v152324 (w368920 : w584885) (mt : w368129) (hq : q ∈ D.X) (o : O ∈ 𝓝[D.X] q) {φ ψ : (ℂ ≃+* ℂ) → w295602 D.n ℝ → Fin r → ℂ}
    (t : ∀ i, TendstoUniformlyOn (fun σ x => φ σ x i) (θ · i) w962180 O ∧ TendstoUniformlyOn (fun σ x => ψ σ x i) (θ · i) w962180 O)
    (g : ∀ᶠ σ in w962180, v364617 K k θ (φ σ) O σ ∧ v364617 K k θ (ψ σ) O σ) :
    (∃ x, Tendsto x w962180 (𝓝[D.X] q) ∧ ∀ᶠ σ in w962180, w478944 (φ σ (x σ)) (ψ σ q)) ∧
      ∃ O' ∈ 𝓝[D.X] q, ∀ᶠ σ in w962180, ∀ x ∈ O', ∀ x' ∈ O', w478944 (φ σ x) (φ σ x') → x = x' := by
  obtain ⟨I, inj, e⟩ := w368920 D K k r θ B q hq
  have h := fun i => (it D _).1.1 (B.2.2.1 i).1.1
  have c1 := fun i => w321856 (K := K) (h i) (g.mono fun σ a => a.1.w499379 w648164 i) (t i).1
  have c2 := fun i => w321856 (K := K) (h i) (g.mono fun σ a => a.2.w499379 w648164 i) (t i).2
  have pc := fun x m => (K.bij.2 x m).2.1
  have w525304 := (K.w464246.2 q hq).tendsto
  obtain ⟨⟨O', o', w842588⟩, m⟩ := mt _ _ _ w962180 _ _ (prod_mem_nhds (Metric.ball_mem_nhds 1 one_pos) (inter_mem (K.op.1.mem_nhds
    (K.bij.2 q hq).1) (Ab.w538269 K.tow122178 hq o))) _ _ (by simp [add_comm]) inj (w268183 fun a => c1 (I a))
  obtain ⟨x, x1, -, w838305⟩ := m _ (w268183 fun a => c2 (I a))
  refine ⟨⟨_, (Ab.w538269 K.tow122178 hq).comp x1.snd_nhds, ((x1.fst_nhds.eventually_ne one_ne_zero).and (eventually_all.2 fun i =>
    show ∀ᶠ σ in w962180, K.hat 1 (φ σ · i) (x σ) = K.hat 1 (ψ σ · i) (1, K.cd q) from ?_)).mono fun σ a =>
      ⟨_, a.1, funext fun i => by simpa [w151962.hat, pc q hq] using (a.2 i).symm⟩⟩, ?_⟩
  · obtain ⟨j, P, p1, p2, y, hy, w042049⟩ := e i
    have w : ∀ (χ : w295602 D.n ℝ → Fin r → ℂ) a, (fun b : Option _ => b.elim (K.hat 1 (χ · i) a) fun l => K.hat 1 (χ · (I l)) a) =
        a.1 ^ 1 • fun b => χ (K.pt a.2) (b.elim i I) := fun χ a => funext fun b => by cases b <;> rfl
    have z : ∀ σ χ a, v364617 K k θ χ O σ → K.pt a.2 ∈ O → eval (fun b : Option _ => b.elim (K.hat 1 (χ · i) a) fun l =>
        K.hat 1 (χ · (I l)) a) (P.map (σ : ℂ →+* ℂ)) = 0 := fun σ χ a u m => by
      obtain ⟨d, rfl, v, v'⟩ := u _ m
      have := ((w648164 D K d).2.2.2.1 _ _ _ ((w648164 D K d).2.2.2.2.1 _ _ _ (fun y b => θ y (b.elim i I)) (fun y b => χ y (b.elim i I)) P
        (fun b => v' _) p1)).2.2.1
      simp only [p2 _ d.ok.1, map_zero, v] at this
      rw [w, w228282.w468798.w145791 (p1.map _), (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ d.ok.2.2.2.1), mul_zero]
    refine w838305 _ _ _ P (fun σ => P.map (σ : ℂ →+* ℂ)) (c1 i) (c2 i) (fun σ => MvPolynomial.support_map_subset _ _)
      (fun m => by simp only [MvPolynomial.coeff_map]; exact w959104 _)
      (g.mono fun σ a b m => ⟨z σ _ b a.1 m.2.2, z σ _ b a.2 m.2.2⟩) fun n => w042049 ?_
    generalize MvPolynomial.pderiv none P = Q at n
    have mm : (fun y => eval (fun b => θ y (b.elim i I)) Q) ∈ w902096 D := by
      clear n
      induction Q using MvPolynomial.induction_on with
      | C a => simp only [MvPolynomial.eval_C]; exact (w902096 D).algebraMap_mem a
      | add a b u v => simp only [map_add]; exact add_mem u v
      | mul_X a b u => simp only [map_mul, MvPolynomial.eval_X]; exact mul_mem u (B.2.2.1 (b.elim i I)).1
    exact (it D _).2.2 0 _ w889667 isPreconnected_connectedComponentIn (fun x m => ⟨(it D _).1.1 mm.1 x m, 0, analyticAt_const,
      .of_forall fun _ => rfl⟩) q hq ((((tendsto_const_nhds.prodMk_nhds w525304).eventually n).and self_mem_nhdsWithin).mono
        fun x a => by simpa [w, pc x a.2] using a.1) hy
  obtain ⟨_, b, -⟩ := B.1
  obtain ⟨i, n : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (b.model.ne q hq)
  have s1 : Tendsto (fun a => a.2.1) (w962180 ×ˢ 𝓝[D.X] q ×ˢ 𝓝[D.X] q) _ := tendsto_fst.comp tendsto_snd
  have s2 : Tendsto (fun a => a.2.2) (w962180 ×ˢ 𝓝[D.X] q ×ˢ 𝓝[D.X] q) _ := tendsto_snd.comp tendsto_snd
  have w630743 := w636601 (t i).1 o ((it D _).2.1 q hq (h i q hq)).1 tendsto_fst s1
  have w367541 := (w636601 (t i).1 o ((it D _).2.1 q hq (h i q hq)).1 tendsto_fst s2).div w630743 n
  rw [div_self n] at w367541
  obtain ⟨_, u1, _, w780697, w991243⟩ := eventually_prod_iff.1 ((w630743.eventually_ne n).and (((w367541.prodMk_nhds (w525304.comp s1)).eventually o').and
    ((tendsto_const_nhds.prodMk_nhds (w525304.comp s2)).eventually o')))
  obtain ⟨W, w247127, w187560⟩ := mem_prod_self_iff.1 w780697
  refine ⟨_, inter_mem w247127 self_mem_nhdsWithin, (u1.and w842588).mono fun σ a x m x' m' ⟨s, _, e⟩ => ?_⟩
  obtain ⟨v1, v2, v3⟩ := w991243 a.1 (w187560 (mk_mem_prod m.1 m'.1))
  rw [← pc x m.2, ← pc x' m'.2]
  exact congrArg (K.pt ·.2) (a.2 v2 v3 (funext fun l => by
    simp [w151962.hat, pc x m.2, pc x' m'.2, e, mul_div_cancel_right₀ s v1]))
include cn w925231 w583709
theorem v807956 (w419095 : w777587) (pf : w682469) (w309973 : w775187) (sp : w830746) (hq : q ∈ D.X) {c} (h : w625294 c q) : ∃ (ρ C : ℝ) (m : ℕ) (G : w295602 D.n ℝ → w427199 D.n ℂ)
    (φ : (ℂ ≃+* ℂ) → w295602 D.n ℝ → Fin r → ℂ) (G' : (ℂ ≃+* ℂ) → w295602 D.n ℝ → w427199 D.n ℂ), D.n < ρ ∧
    (∀ i, TendstoUniformlyOn (fun σ x => φ σ x i) (θ · i) w962180 (w283160 D q ρ)) ∧ (∀ y ∈ w283160 D q ρ, (G y).det ≠ 0 ∧
      ∀ x, Tendsto x w962180 (𝓝[D.X] y) → Tendsto (fun σ => G' σ (x σ)) w962180 (𝓝 (G y))) ∧ ∀ᶠ σ in w962180, K.w031389 (c σ) k θ (φ σ) ∧
    v364617 K k θ (φ σ) (w283160 D q ρ) σ ∧ ∀ x ∈ w283160 D q ρ, ‖φ σ x‖ ≤ C ∧ ∀ y ∈ D.X, w478944 (φ σ x) (σ ∘ θ y) → ∃ d : w773707 D, d.σ = σ ∧
      d.y = y ∧ d.y' = x ∧ K.w031389 d k θ (φ σ) ∧ d.h * (G y).map σ = d.s ^ (k * m) • ((c σ).h * G' σ x) ∧
        K.lam d ^ k = K.lam (c σ) ^ k := by
  obtain ⟨⟨_, -, g2, w731638⟩, -⟩ := w419095 D K _ _ _ B
  obtain ⟨⟨m, G⟩, g, w586492⟩ := w731638 q hq
  replace g : v514832 D (k * m) G := g2 _ g
  obtain ⟨𝒯, b, -⟩ := B.1
  obtain ⟨T, hT, t0⟩ := b.model.w344779 q hq
  choose O o φ w143137 w864767 using fun i => (w309973 D K k (θ · i) q hq (by
    simpa only [mul_one] using (pf D K _ _ _ B q hq 1).1 (θ · i) (by rw [mul_one]; exact w439201 cn B i))).2.2 c h.1 h.2
  choose O' o' G' w674276 w780643 using fun a l => (w309973 D K _ _ q hq ((pf D K _ _ _ B q hq m).2 G g a l)).2.2 c h.1 h.2
  have w130284 : ∀ f ∈ D.w414667, ∀ y ∈ D.X, ContinuousWithinAt f D.X y := fun f a y u => ((it D f).2.1 y u ((it D f).1.1 a.1 y u)).1
  have w630743 : Tendsto (fun a i => φ i a.1 a.2) (w962180 ×ˢ 𝓝[D.X] q) (𝓝 (θ q)) := tendsto_pi_nhds.2 fun i =>
    w636601 (w864767 i) (o i) (w130284 _ (b.w499379 i) q hq) tendsto_fst tendsto_snd
  have w367541 : Tendsto (fun a => (of fun i l => G' i l a.1 a.2)) (w962180 ×ˢ 𝓝[D.X] q) (𝓝 (G q)) := tendsto_pi_nhds.2 fun i =>
    tendsto_pi_nhds.2 fun l => w636601 (w780643 i l) (o' i l) (w130284 _ (g.1 i l) q hq) tendsto_fst tendsto_snd
  have w030712 : Tendsto G (𝓝[D.X] q) (𝓝 (G q)) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun l => w130284 _ (g.1 i l) q hq
  have d0 : ∀ᶠ M in 𝓝 (G q), M.det ≠ 0 := continuous_id.matrix_det.continuousAt.eventually_ne w586492
  obtain ⟨_, u1, _, w780697, w991243⟩ := eventually_prod_iff.1 ((w367541.eventually d0).and ((w630743.eventually_ne (b.model.ne q hq)).and
    (((tendsto_finsetProd T fun i _ => tendsto_pi_nhds.1 w630743 i).eventually_ne t0).and
      (w630743.norm.eventually_le_const (lt_add_one _)))))
  obtain ⟨ρ, -, n, -, s, -⟩ := (w925231 D q hq).2.2.2 _ ((w780697.and (w030712.eventually d0)).and ((eventually_all.2 o).and
    (eventually_all.2 fun i => eventually_all.2 (o' i))))
  obtain ⟨op, p0, -⟩ := w583709 D q hq ρ
  refine ⟨ρ, ‖θ q‖ + 1, m, G, fun σ x i => φ i σ x, fun σ x => of fun i l => G' i l σ x, n,
    fun i => (w864767 i).mono fun x a => (s a).2.1 i, fun y a => ⟨(s a).1.2, fun x t => tendsto_pi_nhds.2 fun i =>
      tendsto_pi_nhds.2 fun l => w636601 ((w780643 i l).mono fun x a => (s a).2.2 i l) (op y a).2 (w130284 _ (g.1 i l) y a.1) tendsto_id t⟩,
    ((h.1.and u1).and ((eventually_all.2 w143137).and (eventually_all.2 fun i => eventually_all.2 (w674276 i)))).mono
      fun σ ⟨⟨a, a'⟩, e, e'⟩ => ?_⟩
  have := sp D K _ _ _ B (c σ) (fun x i => φ i σ x) m G (fun x => of fun i l => G' i l σ x) _ g (fun i => (e i).1)
    (fun i l => (e' i l).1) op (inter_self (w283160 D q ρ) ▸ (w925231 D q hq).2.2.1 q hq ρ) (a.2.2.1.symm ▸ (p0 n).1)
    fun x u => ⟨fun i => (e i).2 x ((s u).2.1 i), fun i l => (e' i l).2 x ((s u).2.2 i l)⟩
  rw [a.1] at this
  have v := fun x u => w991243 a' (s (a := x) u).1.1
  refine ⟨fun i => (e i).1, fun x u => ?_, fun x u => ⟨(v x u).2.2.2, fun y w => (this x u).2 y w (v x u).1⟩⟩
  obtain ⟨y, w, z⟩ := (this x u).1 𝒯 b ⟨T, hT, (v x u).2.2.1⟩ (v x u).2.1
  exact ((this x u).2 y w (v x u).1 z).imp fun d z => ⟨z.1, z.2.2.1, z.2.2.2.1⟩
omit B
include rk
theorem w749342 (ch : N.w722121) (w109143 : N.w781405) (f670928 : w612598) (el : w159209) (w419095 : w777587) (pf : w682469) (w309973 : w775187) (sp : w830746) (w368920 : w584885) (un : w747509)
    (w384715 : w705571) (w326395 : w755344) (mt : w368129) : w432984 := by
  intro D K k r θ B p hp
  have ne := fun q => w305471 w648164 ch w109143 K hp.1 ((el D).1 p hp).1 (q := q)
  obtain ⟨c, hc⟩ := ne p hp.1
  obtain ⟨ρ, C, m, G, φ, G', n, t1, t2, g⟩ := v807956 (K := K) cn w648164 it w925231 w583709 B w419095 pf w309973 sp hp.1 hc
  obtain ⟨op, p0, -⟩ := w583709 D p hp.1 ρ
  obtain ⟨p0, co⟩ := p0 n
  have pre : ∀ ρ, IsPreconnected (w283160 D p ρ) := fun ρ => inter_self (w283160 D p ρ) ▸ (w925231 D p hp.1).2.2.1 p hp.1 ρ
  have pu := pre ρ
  refine ⟨ρ, ?_⟩
  generalize w283160 D p ρ = U at t1 t2 g op p0 co pu ⊢
  have w130284 : ∀ f ∈ D.w414667, ∀ y ∈ D.X, ContinuousWithinAt f D.X y := fun f a y u => ((it D f).2.1 y u ((it D f).1.1 a.1 y u)).1
  obtain ⟨S, hS⟩ : ∃ S : (ℂ ≃+* ℂ) → ℕ → w585939 D → w585939 D, ∀ σ w f f', (c σ).y' = p → K.J (c σ) w f f' → (∀ x ∈ U, w608761 D f' x) →
      EqOn f' (S σ w f) U := ⟨fun σ w f => Classical.epsilon fun f' => K.J (c σ) w f f' ∧ ∀ x ∈ U, w608761 D f' x,
    fun σ w f f' e a b => by
      have := Classical.epsilon_spec (p := fun f' => K.J (c σ) w f f' ∧ ∀ x ∈ U, w608761 D f' x) ⟨f', a, b⟩
      exact (it D _).2.2 _ _ op pu (fun x u => ⟨b x u, this.2 x u⟩) p p0 (e ▸ (w145165 w648164 a).1 this.1)⟩
  have w093797 : ∀ᶠ σ in w962180, EqOn (fun y i => S σ k (θ · i) y) (φ σ) U := (hc.1.and g).mono fun σ a x u => funext fun i =>
    (hS σ k _ _ a.1.2.2.1 (a.2.1 i) (a.2.2.1.w499379 w648164 i) u).symm
  have al : ∀ᶠ σ in w962180, ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → w585939 D), (∀ i, w879198 D (k * j i) (f i)) →
      (∀ i, K.J (c σ) (k * j i) (f i) (S σ (k * j i) (f i))) ∧ ∀ x ∈ U, ∃ d, w588642 K k θ (φ σ) σ x d ∧
        ∀ i, K.J d (k * j i) (f i) (S σ (k * j i) (f i)) := (hc.1.and g).mono fun σ ⟨a, b⟩ ι _ j f h => by
    have w253539 : (c σ).y' ∈ U := a.2.2.1.symm ▸ p0
    obtain ⟨f', u, v⟩ := w384715 D K k r θ B (c σ) (φ σ) U ι j f op co (by rw [a.1]; exact b.2.1) w253539 b.1 h
    rw [a.1] at v
    have e := fun i => hS σ _ _ _ a.2.2.1 (u i) fun x m => (v x m).elim fun d z => z.1.2.1 ▸ w499379 w648164 (z.2 i)
    refine ⟨fun i => w917840 w648164 (u i) op w253539 (e i), fun x m => ?_⟩
    obtain ⟨d, z, z'⟩ := v x m
    exact ⟨d, z, fun i => w917840 w648164 (z' i) op (z.2.1.symm ▸ m) (e i)⟩
  have cg : ∀ j f, w879198 D (k * j) f → ∀ q ∈ U, ∀ x, Tendsto x w962180 (𝓝[D.X] q) →
      Tendsto (fun σ => S σ (k * j) f (x σ)) w962180 (𝓝 (f q)) := fun j f h q hq x hx => by
    obtain ⟨A, a0, a⟩ := w375114 (K := K) w648164 rk B h
    obtain ⟨O, o, f', u, v⟩ := (w309973 D K _ f p hp.1 ((pf D K _ _ _ B p hp.1 j).1 f h)).2.2 c hc.1 hc.2
    obtain ⟨ρ', -, n', -, s, -⟩ := (w925231 D p hp.1).2.2.2 _ (inter_mem o (op p p0).2)
    obtain ⟨op', p1, -⟩ := w583709 D p hp.1 ρ'
    have w := al.mono fun σ b => b Unit (fun _ => j) (fun _ => f) fun _ => h
    have z : ∀ᶠ σ in w962180, ∀ x ∈ U, w608761 D (S σ (k * j) f) x ∧ ‖S σ (k * j) f x‖ ≤ A * C ^ j := ((w.and a).and g).mono
      fun σ b x m => (b.1.1.2 x m).elim fun d e => ⟨e.1.2.1 ▸ w499379 w648164 (e.2 ()), (b.1.2 x d _ _ e.1 (e.2 ())).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b.2.2.2 x m).1 j) a0)⟩
    exact w957243 w326395 K op pu (fun x m => (it D f).1.1 h.1.1 x (op x m).1) z p0 (op' p (p1 n').1).2
      ((v.mono fun x m => (s m).1).congr ((((hc.1.and u).and w).and z).mono fun σ b => (it D _).2.2 _ _ op' (pre ρ')
        (fun x m => ⟨b.1.1.2.2 x (s m).1, (b.2 x (s m).2).1⟩) p (p1 n').1
          (b.1.1.1.2.2.1 ▸ (w145165 w648164 b.1.1.2.1).1 (b.1.2.1 ())))) hq hx
  have : Nonempty (w773707 D) := ⟨c (.refl ℂ)⟩
  suffices H : ∀ q ∈ U, ∃ d : (ℂ ≃+* ℂ) → w773707 D, (∀ᶠ σ in w962180, (d σ).σ = σ ∧ (d σ).y = q ∧ K.lam (d σ) ^ k = K.lam (c σ) ^ k) ∧
      Tendsto (fun σ => (d σ).y') w962180 (𝓝 q) ∧ Tendsto (fun σ => (d σ).h) w962180 (𝓝 1) ∧
      (∀ w f, k ∣ w → w879198 D w f → ∀ᶠ σ in w962180, K.J (d σ) w f (S σ w f)) ∧ ∃ O ∈ 𝓝[D.X] q, ∀ᶠ σ in w962180, ∀ x ∈ O, ∀ x' ∈ O,
        w478944 (fun i => S σ k (θ · i) x) (fun i => S σ k (θ · i) x') → x = x' by
    choose! d hd using H
    exact ⟨S, d, n, fun q hq => ⟨((hd q hq).1.and (hd p p0).1).mono fun σ a => ⟨a.1.1, a.1.2.1, a.1.2.2.trans a.2.2.2.symm⟩,
      (hd q hq).2⟩, fun ι _ j f h => (al.and w093797).mono fun σ a x m => ((a.1 ι j f h).2 x m).imp fun d z =>
        ⟨w588642.v694194 w648164 z.1 op m a.2, z.2⟩⟩
  intro q hq
  have hx := (op q hq).1
  obtain ⟨c', hc'⟩ := ne q hx
  obtain ⟨ρ', _, _, _, ψ, _, n', s1, -, g'⟩ := v807956 (K := K) cn w648164 it w925231 w583709 B w419095 pf w309973 sp hx hc'
  obtain ⟨op', q0, -⟩ := w583709 D q hx ρ'
  obtain ⟨⟨x, x1, w838305⟩, O, o, w842588⟩ := v152324 (K := K) w648164 it B w368920 mt hx (inter_mem (op q hq).2 (op' q (q0 n').1).2)
    (fun i => ⟨(t1 i).mono inter_subset_left, (s1 i).mono inter_subset_right⟩)
    ((g.and g').mono fun σ a => ⟨fun y u => a.1.2.1 y u.1, fun y u => a.2.2.1 y u.2⟩)
  have w766109 := x1.eventually (op q hq).2
  have : w962180.NeBot := neBot_of_le (f := pure (RingEquiv.refl ℂ)) (le_inf ((pure_le_principal _).2 fun _ _ => rfl)
    (le_iInf fun z => tendsto_iff_comap.1 (tendsto_pure_nhds (fun σ : ℂ ≃+* ℂ => σ z) _)))
  obtain ⟨d, hd⟩ := (((g.and w766109).and ((hc'.1.and g').and w838305)).mono fun σ a => (a.1.1.2.2 _ a.1.2).2 q hx (by
    obtain ⟨-, ⟨⟨a1, a2, a3, -⟩, w560602, -⟩, s, s0, e⟩ := a
    obtain ⟨s', s1, e'⟩ := w400646.w746218 w648164 w560602
    rw [a1, a2, a3, e, smul_smul] at e'
    exact ⟨_, mul_ne_zero s1 s0, e'⟩)).choice
  have val : ∀ᶠ σ in w962180, ∀ w f f', K.J (d σ) w f f' → σ (f q) = (d σ).s ^ w * f' (x σ) := hd.mono fun σ a w f f' h => by
    have := ((w648164 D K _).2.2.2.1 _ _ _ h).2.2.1
    rwa [a.1, a.2.1, a.2.2.1] at this
  have sk : ∀ j, Tendsto (fun σ => (d σ).s ^ (k * j)) w962180 (𝓝 1) := fun j => by
    obtain ⟨_, b, -⟩ := B.1
    obtain ⟨i, n : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (b.model.ne q hx)
    have a := w636601 (t1 i) (op q hq).2 (w130284 _ (b.w499379 i) q hx) tendsto_id x1
    have := ((w959104 (θ q i)).div a n).pow j
    rw [div_self n, one_pow] at this
    refine this.congr' ?_
    filter_upwards [hd, val, a.eventually_ne n] with σ w617143 w020316 w209388
    exact (congrArg (· ^ j) ((div_eq_iff w209388).2 (w020316 _ _ _ (w617143.2.2.2.1 i)))).trans (pow_mul _ _ _).symm
  refine ⟨d, hd.mono fun σ a => ⟨a.1, a.2.1, a.2.2.2.2.2⟩, (x1.mono_right nhdsWithin_le_nhds).congr'
    (hd.mono fun σ a => a.2.2.1.symm), ?_, ?_, _, inter_mem o (op q hq).2, (w842588.and w093797).mono fun σ a y u y' u' e =>
      a.1 y u.1 y' u'.1 (by rw [← a.2 u.2, ← a.2 u'.2]; exact e)⟩
  · have u := mul_nonsing_inv _ (t2 q hq).1.isUnit
    have := ((sk m).smul (hc.2.mul ((t2 q hq).2 x x1))).mul (w698043 (G q)⁻¹)
    rw [one_smul, one_mul, u] at this
    refine this.congr' (hd.mono fun σ a => ?_)
    beta_reduce
    rw [← a.2.2.2.2.1, mul_assoc, ← Matrix.map_mul, u, Matrix.map_one _ (map_zero σ) (map_one σ), mul_one]
  rintro _ f ⟨j, rfl⟩ h
  obtain ⟨e, he, -⟩ := f670928 D
  obtain ⟨j₁, f₁, 𝒪, _, _, _, r1, w802905, -, w538570, w179563, -⟩ := (rk D K k _ θ B).2 Unit (fun _ => j) (fun _ => f) (fun _ => h) q hx
  have one : ∀ w f, ∀ y ∈ D.X, w964983.v276258 D 1 w f y = f y := fun w f y u => by rw [w240050.K.w081364, L.w533388, w240050.K.w944984 cn u]
  have sep : ∀ᶠ σ in w962180, ∀ β ∈ 𝒪, σ (w964983.v276258 D β (k * j₁) f₁ q) = (d σ).s ^ (k * j₁) * S σ (k * j₁) f₁ (x σ) → β = 1 :=
    (eventually_all_finset _).2 fun β b => (eq_or_ne β 1).elim (fun z => .of_forall fun _ _ => z) fun z =>
      (((w959104 _).sub ((sk j₁).mul (cg j₁ f₁ r1 q hq x x1))).eventually_ne (sub_ne_zero.2 fun w => z (w538570 b w802905
        (w.trans ((one_mul _).trans (one _ _ q hx).symm))))).mono fun σ w v => (w (sub_eq_zero.2 v)).elim
  filter_upwards [al, w766109, hd, val, sep] with σ a1 a2 a3 w560602 w531508
  obtain ⟨d', u, v⟩ := (a1 Bool (cond · j j₁) (cond · f f₁) fun b => by cases b <;> assumption).2 _ a2
  obtain ⟨-, β, b, -, -, w⟩ := un D K k r θ B e (d σ) d' _ he a3.2.2.2.1 (u.1.trans a3.1.symm) (u.2.1.trans a3.2.2.1.symm) u.2.2
  obtain ⟨β', b', z⟩ := w179563 β b
  obtain rfl := w531508 β' b' ((congrArg σ (z q hx).1.symm).trans (w560602 _ _ _ ((w _ _ _).1 (v false))))
  exact w560522 w648164 ((w _ _ _).1 (v true)) fun y m => ((z y m).2 ()).trans (one _ _ y m)

end w581521.w240050.w232220
