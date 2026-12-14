import P.M84293
import P.M54230

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.K
open Matrix Complex Filter Topology Metric Submodule Set Module
open MvPolynomial (eval C X)
open w964983.P (w902096)
open w810138 (w478944 ex)
variable {D : w063846} {r k M : ℕ} {θ : w295602 D.n ℝ → Fin r → ℂ}

theorem v761929 {S : Type} (θ : S → Fin r → ℂ) (W : Submodule ℂ (Fin r → ℂ))
    (h : ∀ f : Fin r → Dual ℂ (Fin r → ℂ), (∀ i, f i ≠ 0) → ∃ p, ∀ i, f i (θ p) ≠ 0) :
    ∃ (B : (Fin r → ℂ) ≃ₗ[ℂ] Fin r → ℂ) (J : Set (Fin r)) (p : Fin r → S) (p₀ : S), (∀ z, z ∈ W ↔ ∀ i ∈ J, B z i = 0) ∧
      (∀ j, B (θ (p j)) j ≠ 0 ∧ ∀ i, i ≠ j → j ∈ J ∨ i ∉ J → B (θ (p j)) i = 0) ∧ B (θ p₀) = 1 := by
  classical
  have sp : span ℂ (range θ) = ⊤ := by_contra fun n => by
    obtain ⟨f, w085608, f1⟩ := exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    obtain ⟨x, a⟩ := DFunLike.ne_iff.1 w085608
    obtain ⟨i, -⟩ := Function.ne_iff.1 (show x ≠ 0 from fun z => a (z ▸ map_zero f))
    exact (h _ fun _ => w085608).elim fun p a => a i (f1 (subset_span ⟨p, rfl⟩))
  obtain ⟨κ, a, -, a1, a2⟩ := exists_linearIndependent' ℂ (W.mkQ ∘ θ)
  rw [range_comp W.mkQ θ, ← map_span, sp, Submodule.map_top, range_mkQ] at a1
  let s := (Basis.mk a2 a1.ge).constr ℂ (θ ∘ a)
  have s1 : W.mkQ ∘ₗ s = .id := (Basis.mk a2 a1.ge).ext fun i =>
    (congrArg W.mkQ (Basis.constr_basis _ ℂ _ i)).trans (Basis.mk_apply a2 a1.ge i).symm
  let π := (LinearMap.id - s ∘ₗ W.mkQ).codRestrict W fun x => (Quotient.mk_eq_zero W).1
    ((map_sub W.mkQ _ _).trans (sub_eq_zero.2 (LinearMap.congr_fun s1 _).symm))
  obtain ⟨κ', a', -, w747348, w583709⟩ := exists_linearIndependent' ℂ (π ∘ θ)
  rw [range_comp π θ, ← map_span, sp, Submodule.map_top, LinearMap.range_eq_top.2 fun w => ⟨w.1, Subtype.ext (by
    simp [π, (Quotient.mk_eq_zero W).2 w.2])⟩] at w747348
  have w : span ℂ (range fun j => (π (θ (a' j))).1) = W := by
    simpa [map_span, ← range_comp, Function.comp_def] using congrArg (Submodule.map W.subtype) w747348
  have m : ∀ x, s x ∈ span ℂ (range (θ ∘ a)) := fun x => (Basis.constr_range _ ℂ).le ⟨x, rfl⟩
  let b := Basis.mk (w583709.sumElim_of_quotient (θ ∘ a) a2) fun x _ => by
    rw [Sum.elim_range, span_union]
    exact mem_sup.2 ⟨_, w.ge (π x).2, _, m _, sub_add_cancel _ _⟩
  have l : b '' range .inl = range fun j => (π (θ (a' j))).1 := (range_comp _ _).symm.trans (by simp [b])
  have l' : b '' range .inr = range (θ ∘ a) := (range_comp _ _).symm.trans (by simp [b])
  let e := b.indexEquiv (Pi.basisFun ℂ (Fin r))
  obtain ⟨p₀, u⟩ := h (fun i => b.coord (e.symm i)) fun i z => by simpa using LinearMap.congr_fun z (b (e.symm i))
  let B := ((b.reindex e).isUnitSMul fun i => (u i).isUnit).equivFun
  have q : ∀ x i, B x i = (b.repr (θ p₀) (e.symm i))⁻¹ * b.repr x (e.symm i) := fun x i => by
    simp [B, Basis.repr_isUnitSMul, Units.smul_def]
  have q0 : ∀ x i, B x (e i) = 0 ↔ b.repr x i = 0 := fun x i => by
    rw [q]
    exact (mul_eq_zero_iff_left (inv_ne_zero (u _))).trans (by rw [e.symm_apply_apply])
  refine ⟨B, e '' range .inr, Sum.elim a' a ∘ e.symm, p₀, fun z => ?_, e.forall_congr_right.1 fun j => ?_,
    funext fun i => (q _ i).trans (inv_mul_cancel₀ (u i))⟩
  · rw [← w, ← l, b.mem_span_image, forall_mem_image]
    simp [q0, subset_def]
  rw [← e.forall_congr_right]
  simp only [Ne, q0, Function.comp, e.symm_apply_apply, e.injective.mem_set_image, e.injective.eq_iff]
  obtain j | j := j
  · have : ∀ i, b.repr (θ (a' j)) (.inl i) = b.repr (b (.inl j)) (.inl i) := fun i => by
      rw [← sub_eq_zero, ← Finsupp.sub_apply, ← map_sub, ← Finsupp.notMem_support_iff]
      exact fun t => by simpa using (b.mem_span_image (s := range .inr)).1 (l'.symm ▸ (by simpa [b, π] using m _ : θ (a' j) - b (.inl j) ∈
        span ℂ (range (θ ∘ a)))) t
    exact ⟨by simp [this], Sum.forall.2 ⟨fun i n _ => by simp [this, Finsupp.single_apply, Ne.symm n], by simp⟩⟩
  · rw [show θ (Sum.elim a' a (.inr j)) = b (.inr j) by simp [b], b.repr_self]
    exact ⟨by simp, fun i n _ => Finsupp.single_eq_of_ne n⟩

theorem w445605 (B : (Fin r → ℂ) →ₗ[ℂ] Fin r → ℂ) {P : MvPolynomial (Fin r) ℂ} {j} (p : P.IsHomogeneous j) :
    ∃ Q : MvPolynomial (Fin r) ℂ, Q.IsHomogeneous j ∧ ∀ x, eval x Q = eval (B x) P :=
  ⟨_, one_mul j ▸ p.aeval (fun i => ∑ l, C (B (Pi.single l 1) i) * X l) fun _ => .sum _ _ _ fun l _ =>
    MvPolynomial.isHomogeneous_C_mul_X _ l, fun x => (MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval x) P).trans
      (congrArg (eval · P) (funext fun i => by
        conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
        simp [mul_comm]))⟩

variable (θ) in
def w236842 : Set (Fin r → ℂ) := {z | (∀ j (P : MvPolynomial (Fin r) ℂ), P.IsHomogeneous j → (∀ y ∈ D.X, eval (θ y) P = 0) →
  eval z P = 0) ∧ ∀ y ∈ D.X, ¬w478944 (θ y) z}

theorem w613309 (B : (Fin r → ℂ) ≃ₗ[ℂ] Fin r → ℂ) {z} (h : z ∈ w236842 θ) : B z ∈ w236842 (B ∘ θ) :=
  ⟨fun _ _ p a => (w445605 B.toLinearMap p).elim fun Q q => (q.2 z).symm.trans (h.1 _ Q q.1 fun y m => (q.2 _).trans (a y m)),
    fun y m ⟨s, a, b⟩ => h.2 y m ⟨s, a, B.injective (b.trans (map_smul B _ _).symm)⟩⟩

theorem w077063 (M0 : 0 < M) {𝒯} (b : D.Base M θ 𝒯) {a : D.w498032} {Θ} (e : a.Ext M θ 𝒯 Θ) {p}
    (m : p ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K)) (z : ∃ j, p.1 j = 0) : Θ p ∈ w236842 θ := by
  refine ⟨fun j P p1 p2 => ?_, fun y u ⟨s, s0, v⟩ => (b.model.w344779 y u).elim fun T t => Finset.prod_ne_zero_iff.2 (fun i w =>
    (congrFun v i).trans_ne (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t.2 i w))) (e.2.1 p m T t.1 z)⟩
  obtain ⟨q, _⟩ := p
  obtain ⟨w087246, x, x1, rfl⟩ := m
  obtain ⟨η, w512593, H⟩ := e.2.2
  refine norm_le_zero_iff.1 (ContinuousWithinAt.closure_le (s := univ.pi fun _ => closedBall 0 1 ∩ {0}ᶜ) (x := q)
    (g := fun _ => 0) (f := fun q => ‖eval (Θ (q, D.co D.y₀ x)) P‖) (mem_closure_pi.2 fun i _ => by
      obtain o | o := eq_or_ne (q i) 0
      · exact closure_mono (inter_subset_inter_left _ ball_subset_closedBall) (isOpen_ball.inter_closure
          ⟨o ▸ mem_ball_self one_pos, dense_compl_singleton 0 _⟩)
      · exact subset_closure ⟨mem_closedBall_zero_iff.2 ((norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 w087246)), o⟩)
    ((MvPolynomial.continuous_eval P).continuousAt.comp (f := fun q => Θ (q, _)) ((e.1 _ ⟨w087246, x, x1, rfl⟩).continuousAt.comp
      (f := fun q => (q, D.co D.y₀ x)) (by fun_prop))).norm.continuousWithinAt continuousWithinAt_const fun q o => ?_)
  have z : ∀ i, 0 ≤ (-I * (M / Real.pi : ℝ) * log (q i)).im := fun i => by
    simp only [neg_mul, mul_assoc, neg_im, I_mul_im, re_ofReal_mul, log_re, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos (norm_nonneg _)
      (mem_closedBall_zero_iff.1 (o i trivial).1))
  obtain ⟨y, w223984⟩ := a.pos _ z x (a.w115587.2 x1)
  obtain ⟨s, s0, y2⟩ := (H x x1).self_of_nhdsWithin (a.w115587.2 x1) _ y (fun i => (neg_lt_zero.2 w512593).trans_le (z i)) w223984
  rw [show (fun i => ex (-I * (M / Real.pi : ℝ) * log (q i) / (2 * M))) = q from funext fun i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
    have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    refine (congrArg exp ?_).trans (exp_log (o i trivial).2)
    push_cast
    field_simp
    rw [I_sq]
    ring] at y2
  have := p2 y w223984.1
  rw [y2, w615984 p1, mul_eq_zero_iff_left (pow_ne_zero j s0)] at this
  exact (norm_eq_zero.2 this).le

theorem w766440 (M0 : 0 < M) (b : w053045 M k θ) (B : (Fin r → ℂ) ≃ₗ[ℂ] Fin r → ℂ) {J : Set (Fin r)}
    (h : ∀ z, z ∈ span ℂ (w236842 θ) ↔ ∀ i ∈ J, B z i = 0) : w053045 M k (B ∘ θ) := by
  classical
  obtain ⟨⟨𝒯, b, t1⟩, w450000, w357546, li, w338389⟩ := b
  have ch : ∀ (f : w585939 D) j, (∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P) ↔
      ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (B (θ y)) P := fun f j =>
    ⟨fun ⟨_, p, a⟩ => (w445605 B.symm.toLinearMap p).imp fun _ q => ⟨q.1, fun y m => by simp [q.2, a y m]⟩,
      fun ⟨_, p, a⟩ => (w445605 B.toLinearMap p).imp fun _ q => ⟨q.1, fun y m => (a y m).trans (q.2 _).symm⟩⟩
  have f1 : ∀ i, D.w387038 M k fun y => B (θ y) i := fun i => (w445605 B.toLinearMap (MvPolynomial.isHomogeneous_X ℂ i)).elim
    fun _ q => by simpa [q.2] using w029398 w357546 q.1
  have pa : ∀ u v, w478944 (B u) (B v) ↔ w478944 u v := fun u v => by simp only [w478944, ← map_smul, B.injective.eq_iff]
  have ex : ∀ {a : D.w498032} {Θ}, a.Ext M θ 𝒯 Θ → a.Ext M (B ∘ θ) (J.toFinset.image ({·})) (B ∘ Θ) := fun e =>
    ⟨fun p m => (v783488.w690583.v957874 B.toLinearMap _).comp (e.1 p m), fun p m => Finset.forall_mem_image.2 fun i a z =>
      (Finset.prod_singleton _ _).trans ((h _).1 (subset_span (w077063 M0 b e m z)) i (mem_toFinset.1 a)),
      e.2.2.imp fun _ a => ⟨a.1, fun x m => (a.2 x m).mono fun _ a z y p q => (pa _ _).2 (a z y p q)⟩⟩
  refine ⟨⟨J.toFinset.image ({·}), ⟨fun i => (f1 i).1, b.full.imp fun _ a => ⟨a.1, fun j f => (a.2 j f).trans (ch f j)⟩,
    ⟨fun y m => B.map_ne_zero_iff.2 (b.model.ne y m), fun y m => by_contra fun n => ?_, fun z _ ⟨_, a, c⟩ d =>
      by_contra fun n => ?_⟩, fun y m y' m' => (pa _ _).trans (b.sep y m y' m'), fun y a s e => b.w729444 y a s fun i => ?_,
    fun a => (b.ext a).elim fun _ e => ⟨_, ex e⟩, b.low.imp fun _ a => ⟨a.1, a.2.1, fun c m => (a.2.2 c m).elim fun _ e =>
      ⟨_, ex e.1, fun p m => B.map_ne_zero_iff.2 (e.2 p m)⟩⟩⟩, Finset.forall_mem_image.2 fun _ _ => rfl⟩, w450000, f1,
    Fintype.linearIndependent_iff.2 fun c e => ?_, fun j f a => (ch f j).1 (w338389 j f a)⟩
  · obtain ⟨T, t, u⟩ := b.model.w344779 y m
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (t1 T t)
    refine u ((Finset.prod_singleton _ _).trans ((span_le (p := LinearMap.ker (LinearMap.proj i))).2 (fun z a =>
      by_contra fun v => (b.model.image z (fun o => v (congrFun o i)) ⟨_, t, by simpa using v⟩ a.1).elim fun y w =>
        a.2 y w.1 w.2) ((h _).2 fun i a => by_contra fun v => n ⟨_, Finset.mem_image_of_mem _ (mem_toFinset.2 a), ?_⟩)))
    simpa using v
  · obtain ⟨i, a', rfl⟩ := Finset.mem_image.1 a
    have := w613309 B.symm (θ := B ∘ θ) ⟨d, fun y m p => n ⟨y, m, p⟩⟩
    rw [show B.symm ∘ B ∘ θ = θ from funext fun _ => B.symm_apply_apply _] at this
    exact c (by simpa using (h _).1 (subset_span this) i (mem_toFinset.1 a'))
  · have d : HasDerivAt (fun t => B (θ (y t))) (s • B (θ (y 0))) 0 := hasDerivAt_pi.2 fun i => (f1 i).1.1.elim fun φ p =>
      ((((p.1.comp (differentiableOn_pi.2 a.1) fun t m => ⟨_, a.2.1 t m, rfl⟩).congr fun t m => p.2 _ (a.2.1 t m)
        ).differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt).congr_deriv (e i)
    simpa using (hasDerivAt_pi.1 (B.symm.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d) i).deriv
  · have : (dotProductEquiv ℂ _ c) ∘ₗ B.toLinearMap = 0 := (Pi.basisFun ℂ _).ext (Fintype.linearIndependent_iff.1 li _
      (funext fun y => .trans (by
        rw [Finset.sum_apply, Finset.sum_apply]
        change _ = ((dotProductEquiv ℂ _ c) ∘ₗ B.toLinearMap) (θ y)
        conv_rhs => rw [pi_eq_sum_univ' (θ y), map_sum]
        simp [mul_comm]) (congrFun e y)))
    exact fun i => by simpa using LinearMap.congr_fun this (B.symm (Pi.single i 1))

theorem w742441 (li : LinearIndependent ℂ fun i (y : D.X) => θ y i) {J : Set (Fin r)}
    (h : ∀ z : Fin r → ℂ, z ∈ span ℂ (w236842 θ) ↔ ∀ i ∈ J, z i = 0) {p : Fin r → {y | D.w296332 y}} {p₀ : {y | D.w296332 y}}
    (p1 : ∀ j, θ (p j) j ≠ 0 ∧ ∀ i, i ≠ j → j ∈ J ∨ i ∉ J → θ (p j) i = 0) (p2 : θ p₀ = 1) : w359927 θ := by
  refine ⟨Subtype.val '' insert p₀ (range p), ((finite_range p).insert _).image _, forall_mem_image.2 fun q _ => q.2,
    fun σ A a b => ?_⟩
  have u : A * A⁻¹ = 1 := mul_nonsing_inv A (Ne.isUnit fun z => by
    obtain ⟨c, c0, e⟩ := exists_vecMul_eq_zero_iff.2 z
    refine c0 (funext fun i => σ.symm.map_eq_zero_iff.1 (Fintype.linearIndependent_iff.1 li (σ.symm ∘ c) (funext fun y => ?_) i))
    simpa using (b 1 (∑ i, C (σ.symm (c i)) * X i) (.sum _ _ _ fun l _ => MvPolynomial.isHomogeneous_C_mul_X _ l)).2
      (fun x _ => by simpa [dotProduct] using (dotProduct_mulVec c A (θ x)).trans (by rw [e, zero_dotProduct])) y y.2)
  generalize A⁻¹ = A' at u
  have u' := mul_eq_one_comm.1 u
  have z : ∀ z ∈ w236842 θ, A' *ᵥ (σ ∘ z) ∈ w236842 θ := fun z m => ⟨fun j P q e => by
    obtain ⟨Q, w087246, w105579⟩ := w445605 A'.mulVecLin q
    obtain ⟨Q, rfl⟩ := MvPolynomial.map_surjective (σ : ℂ →+* ℂ) σ.surjective Q
    replace w087246 := w087246.of_map σ.injective
    exact (w105579 _).symm.trans ((MvPolynomial.map_eval (σ : ℂ →+* ℂ) z Q).symm.trans (σ.map_eq_zero_iff.2 (m.1 j Q w087246
      ((b j Q w087246).2 fun x hx => by rw [w105579, mulVecLin_apply, mulVec_mulVec, u', one_mulVec, e x hx])))),
    fun x hx ⟨s, s0, e⟩ => (a x hx).elim fun y ⟨v, ⟨t, t0, w⟩, _⟩ => m.2 y v ⟨σ.symm (s / t),
      σ.symm.map_ne_zero_iff.2 (div_ne_zero s0 t0), funext fun i => σ.injective (by
        have := congrFun (congrArg A.mulVec e) i
        rw [mulVec_mulVec, u, one_mulVec, mulVec_smul] at this
        rw [Pi.smul_apply, smul_eq_mul, map_mul, σ.apply_symm_apply, show σ (θ y i) = t * _ from congrFun w i,
          div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ t0]
        exact this)⟩⟩
  have k : ∀ q ∈ insert p₀ (range p), ∃ t : ℂ, t ≠ 0 ∧ ∀ i, ∑ l, A' i l * σ (θ q l) = t * θ q i := fun q m => by
    obtain ⟨y, -, ⟨t, t0, w⟩, e⟩ := a q q.2.1
    obtain rfl := e ⟨q, m, rfl⟩
    exact ⟨t, t0, congrFun ((congrArg A'.mulVec w).trans (by rw [mulVec_smul, mulVec_mulVec, u', one_mulVec]; rfl))⟩
  have d : ∀ i j, i ≠ j → j ∈ J ∨ i ∉ J → (∀ l, l ≠ j → A' i l * σ (θ (p j) l) = 0) → A' i j = 0 := fun i j n o e => by
    obtain ⟨t, -, w⟩ := k _ (.inr ⟨j, rfl⟩)
    have := w i
    rwa [Finset.sum_eq_single j (fun l _ => e l) (by simp), (p1 j).2 i n o, mul_zero,
      mul_eq_zero_iff_right (σ.map_ne_zero_iff.2 (p1 j).1)] at this
  have d1 := fun i j n o => d i j n (.inl o) fun l v => by rw [(p1 j).2 l v (.inl o), map_zero, mul_zero]
  obtain ⟨t, t0, w⟩ := k _ (.inl rfl)
  refine ⟨t⁻¹, inv_ne_zero t0, ?_⟩
  have dg : ∀ i j, i ≠ j → A' i j = 0 := fun i j n => (em (j ∈ J)).elim (d1 i j n) fun o => (em (i ∈ J)).elim
    (fun v => by
      simpa using (span_le (p := LinearMap.ker (dotProductEquiv ℂ _ (σ.symm ∘ A' i)))).2 (fun x m => σ.injective (by
        simpa [dotProduct, mulVec] using (h _).1 (subset_span (z x m)) i v)) ((h (Pi.single j 1)).2 fun l m =>
          Pi.single_eq_of_ne (ne_of_mem_of_not_mem m o) _))
    fun v => d i j n (.inr v) fun l e => (em (l ∈ J)).elim
      (fun m => mul_eq_zero_of_left (d1 i l (ne_of_mem_of_not_mem m v).symm m) _) fun m => by
        rw [(p1 j).2 l e (.inr m), map_zero, mul_zero]
  rw [show A' = t • 1 from Matrix.ext fun i j => (eq_or_ne i j).elim (fun e => by
    simpa [← e, p2, Fintype.sum_eq_single i fun l n => dg i l n.symm] using w i) fun n => by
      simp [dg i j n, n], mul_smul_comm, mul_one] at u
  exact (eq_inv_smul_iff₀ t0).2 u

theorem w225675 (w130284 : v783488.w832119) (w924829 : F.w311857) (w059456 : F.w406020) (bs : w175482) : w876214 := fun D => by
  obtain ⟨c, -⟩ := w130284 D
  have := v202846 (D := D) w924829
  have up : ∀ {M k r} {θ : w295602 D.n ℝ → Fin r → ℂ}, 0 < M → w053045 M k θ → ∃ η : w295602 D.n ℝ → Fin r → ℂ, w053045 M k η ∧ w359927 η :=
    fun {M k r θ} M0 b => by
    obtain ⟨B, J, p, p₀, h, p1, p2⟩ := v761929 (fun y : {y | D.w296332 y} => θ y) (span ℂ (w236842 θ)) fun f w085608 => by_contra fun n => by
      have e : ∀ i y, f i (θ y) = (∑ l, f i (Pi.basisFun ℂ _ l) • fun y => θ y l) y := fun i y => by
        conv_lhs => rw [pi_eq_sum_univ' (θ y), map_sum]
        simp [mul_comm]
      let F := fun i => (⟨_, sum_mem (t := .univ) fun l _ => (w902096 D).smul_mem (b.2.2.1 l).1 (f i (Pi.basisFun ℂ _ l))⟩ : w902096 D)
      refine Finset.prod_ne_zero_iff.2 (fun i (_ : i ∈ Finset.univ) z => w085608 i ((Pi.basisFun ℂ _).ext
        (Fintype.linearIndependent_iff.1 b.2.2.2.1 _ (funext fun y => ?_)))) ((map_prod (v163401 D).rangeRestrict F _).symm.trans
          (Subtype.ext (funext fun y => norm_le_zero_iff.1 (ContinuousWithinAt.closure_le (g := fun _ => 0)
            (f := fun x => ‖(∏ i, F i).1 x‖) ((w059456 D).2.2 ⊤ y.1 ⟨y.2, fun _ _ _ _ => trivial, L.w889875⟩)
              ((w964983.P.w054161 c (∏ i, F i).2.1 _ y.2).mono fun _ a => a.1.1).norm continuousWithinAt_const
                fun x a => (norm_eq_zero.2 ((map_prod (ev x) F _).trans ?_)).le))))
      · simpa [F] using show (F i).1 y = 0 from congrFun (Subtype.ext_iff.1 z) y
      · exact by_contra fun v => n ⟨⟨x, a.2⟩, fun i => (e i x).trans_ne (Finset.prod_ne_zero_iff.1 v i (Finset.mem_univ i))⟩
    have b' := w766440 M0 b B h
    refine ⟨_, b', w742441 b'.2.2.2.1 (J := J) (B.surjective.forall.2 fun z => .trans ⟨fun a => ?_, fun a =>
      (span_le (p := (span ℂ _).comap B.toLinearMap)).2 (fun _ a => subset_span (w613309 B a)) a⟩ (h z)) p1 p2⟩
    simpa [Function.comp_def] using (span_le (p := (span ℂ _).comap B.symm.toLinearMap)).2
      (fun _ a => subset_span (w613309 B.symm a)) a
  obtain ⟨j, r, θ, b⟩ := bs D 3 1 three_pos dvd_rfl one_pos
  choose w r η h1 h2 using show ∀ M, ∃ (w r : ℕ) (η : w295602 D.n ℝ → Fin r → ℂ), (M = 3 → w = 1 * j) ∧ (0 < M → 3 ∣ M →
      1 * j ∣ w ∧ w053045 M w η ∧ w359927 η) from fun M => by
    obtain ⟨η, e⟩ := up three_pos b
    by_cases n : M ≠ 3 ∧ 0 < M ∧ 3 ∣ M
    · obtain ⟨_, _, _, b⟩ := bs D M _ n.2.1 n.2.2 b.2.1
      exact (up n.2.1 b).elim fun η e => ⟨_, _, η, (n.1 · |>.elim), fun _ _ => ⟨dvd_mul_right _ _, e⟩⟩
    · exact ⟨_, _, η, fun _ => rfl, fun p q => ⟨dvd_rfl, (by_contra fun o => n ⟨o, p, q⟩ : M = 3) ▸ e⟩⟩
  exact ⟨⟨w, r, η, fun M p q => h1 3 rfl ▸ h2 M p q⟩⟩

end w581521.w240050.K
