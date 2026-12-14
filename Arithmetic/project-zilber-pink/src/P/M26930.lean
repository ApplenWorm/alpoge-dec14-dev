import P.M50531
import P.M26917
import P.M06671
import P.M09712
import P.M88619
import P.M50359

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open Matrix Filter Topology w581521.L Asymptotics
open NormedSpace (exp)
open W (w997872 w093127)
section
variable {𝔸 ι : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] {C : Submonoid 𝔸}
  (cl : IsClosed (C : Set 𝔸)) {l : Filter ι} [l.NeBot] {r : ι → ℝ} {x : ι → 𝔸} {X Y : 𝔸}
include cl
theorem v341924 (m : ∀ᶠ i in l, exp (x i) ∈ C) (hr : Tendsto r l atTop) (h : Tendsto (fun i => r i • x i) l (𝓝 X)) : exp X ∈ C := by
  have t := (tendsto_nat_floor_div_atTop.comp hr).smul h
  rw [one_smul] at t
  refine cl.mem_of_tendsto ((NormedSpace.exp_continuous.tendsto X).comp t) ?_
  filter_upwards [m, hr.eventually_gt_atTop 0] with i a b
  simp only [Function.comp, smul_smul, div_mul_cancel₀ _ b.ne', Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul]
  exact pow_mem a _
theorem w377887 (m : ∀ i, exp (x i) ∈ C ∧ exp (-x i) ∈ C) (hr : Tendsto r l atTop) (h : Tendsto (fun i => r i • x i) l (𝓝 X)) (t : ℝ) :
    exp (t • X) ∈ C := by
  rcases lt_trichotomy t 0 with n | rfl | p
  · exact v341924 cl (.of_forall fun i => (m i).2) (hr.const_mul_atTop (neg_pos.2 n)) (by simpa [mul_smul] using h.const_smul t)
  · simpa using one_mem C
  · exact v341924 cl (.of_forall fun i => (m i).1) (hr.const_mul_atTop p) (by simpa [mul_smul] using h.const_smul t)
theorem w393972 (hX : ∀ t : ℝ, exp (t • X) ∈ C) (hY : ∀ t : ℝ, exp (t • Y) ∈ C) : exp (X + Y) ∈ C := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  have d : HasDerivAt (fun t : ℝ => exp (t • X) * exp (t • Y)) (X + Y) 0 := by
    simpa using (hasDerivAt_exp_smul_const X (0 : ℝ)).fun_mul (hasDerivAt_exp_smul_const Y (0 : ℝ))
  have e : exp ((0 : ℝ) • X) * exp ((0 : ℝ) • Y) = exp 0 := by simp
  have k := (h.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm).tendsto_slope_zero_right
  simp only [Function.comp, e, h.localInverse_apply_image, sub_zero, zero_add] at k
  exact v341924 cl (((e ▸ d.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).eventually h.eventually_right_inverse |>.mono fun t a =>
    a.symm ▸ mul_mem (hX t) (hY t)) tendsto_inv_nhdsGT_zero k
end
section
open scoped Matrix.Norms.Operator
variable {n : ℕ} {C : Submonoid (w427199 n ℝ)} (cl : IsClosed (C : Set (w427199 n ℝ))) {X Y : w427199 n ℝ}
include cl
theorem w097975 {r : ℕ → ℝ} {x : ℕ → w427199 n ℝ} (m : ∀ i, exp (x i) ∈ C ∧ exp (-x i) ∈ C) (hr : Tendsto r atTop atTop)
    (h : Tendsto (fun i => r i • x i) atTop (𝓝 X)) (t : ℝ) : exp (t • X) ∈ C := w377887 cl m hr h t
theorem w930828 (hX : ∀ t : ℝ, exp (t • X) ∈ C) (hY : ∀ t : ℝ, exp (t • Y) ∈ C) : exp (X + Y) ∈ C := w393972 cl hX hY
end

theorem w597661 {D : w063846} {g g' : w427199 D.n ℝ} (a : w954675 D.L g) (i : g * g' = 1) {x} (hx : x ∈ D.X) (f : g *ᵥ x = x) :
    ∃ N : ℕ → ℕ, Tendsto (fun k => g ^ (N k + 1)) atTop (𝓝 1) := by
  obtain ⟨K, -, hK⟩ := w399875.w497977.w536605 D
  have b : ∀ {g g' : w427199 D.n ℝ}, w954675 D.L g → g * g' = 1 → g *ᵥ x = x → ∀ k : ℕ, g ^ k ∈ Set.univ.pi fun _ => Set.univ.pi fun _ =>
      Set.Icc (-(K * ((1 + ‖x‖) * (1 + ‖x‖)))) (K * ((1 + ‖x‖) * (1 + ‖x‖))) := fun {g g'} a i f k p _ q _ => by
    have : g ^ k *ᵥ x = x := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, f, ih]
    exact abs_le.1 ((hK _ ⟨isUnit_det_of_right_inverse (pow_mul_pow_eq_one k i), E.w590302.w011938 a k⟩ x hx p q).trans_eq (by rw [this]))
  have c := isCompact_univ_pi fun _ : Fin D.n => isCompact_univ_pi fun _ : Fin D.n =>
    isCompact_Icc (a := -(K * ((1 + ‖x‖) * (1 + ‖x‖)))) (b := K * ((1 + ‖x‖) * (1 + ‖x‖)))
  have i' := mul_eq_one_comm.1 i
  obtain ⟨⟨A, A'⟩, -, φ, w097175, t⟩ := IsCompact.tendsto_subseq (X := w523590 D.n × w523590 D.n) (c.prod c)
    (x := fun k => (of.symm (g ^ k), of.symm (g' ^ k))) fun k =>
    ⟨b a i f k, b (a.v308409 i) i' (by nth_rewrite 1 [← f]; rw [mulVec_mulVec, i', one_mulVec]) k⟩
  have t1 : Tendsto (fun k => g ^ φ k) atTop (𝓝 (of A)) := t.fst_nhds
  have t2 : Tendsto (fun k => g' ^ φ k) atTop (𝓝 (of A')) := t.snd_nhds
  choose N hN using fun k => Nat.exists_eq_add_of_lt (w097175 (Nat.lt_succ_self k))
  refine ⟨N, tendsto_nhds_unique ((t1.mul t2).congr fun k => pow_mul_pow_eq_one _ i) tendsto_const_nhds ▸
    ((t1.comp (tendsto_add_atTop_nat 1)).mul t2).congr fun k => ?_⟩
  rw [Function.comp, show φ (k + 1) = N k + 1 + φ k by have := hN k; simp only [Nat.succ_eq_add_one] at this; omega, pow_add _ _ (φ k),
    mul_assoc, pow_mul_pow_eq_one _ i, mul_one]

theorem w341265 (gp : v508713) {D : w063846} {C : Submonoid (w427199 D.n ℝ)} (cl : IsClosed (C : Set (w427199 D.n ℝ))) (top : ∀ v, exp (ad D.L ℝ v) ∈ C) :
    w997872 D ⊆ C := by
  obtain ⟨-, -, w731638, w969539, -⟩ := gp D
  have nb : ∀ᶠ g in 𝓝[{g | N.v298013 D g}] 1, g ∈ C := mem_of_superset (w969539 _ univ_mem) (by
    rintro _ ⟨v, -, rfl⟩
    exact top v)
  refine fun g m => isPreconnected_connectedComponentIn.induction₂' (fun a b => a ∈ C → b ∈ C) (fun a w845128 => ?_)
    (fun _ _ _ _ _ _ p q => q ∘ p) (w736102 D) m (one_mem C)
  by_cases h : a ∈ C
  · have : Tendsto (a⁻¹ * ·) (𝓝[w997872 D] a) (𝓝[{g | N.v298013 D g}] 1) := tendsto_nhdsWithin_iff.2
      ⟨nonsing_inv_mul a (w731638 a w845128).1.1.1 ▸ ((continuous_const_mul _).tendsto a).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun b w841755 => (w731638 _ ((w731638 _ (w731638 a w845128).2.1).2.2 b w841755)).1.1⟩
    exact (this.eventually nb).mono fun b k => ⟨fun _ => mul_nonsing_inv_cancel_left a b (w731638 a w845128).1.1.1 ▸ mul_mem h k, fun _ => h⟩
  · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (cl.isOpen_compl.mem_nhds h) fun b k => ⟨fun p => (h p).elim, fun p => (k p).elim⟩)
theorem w883230 (gp : v508713) (w084346 : w476069.w856916) {D : w063846} {M : ℕ} {τ : w427199 D.n ℚ} (sp : W.v699051 D) (M0 : 0 < M) (iso : D.v463352 D τ) {x} (hx : x ∈ D.X)
    (fx : w093127 τ *ᵥ x = x) (w086941 : ¬ IsOfFinOrder τ) {C : Submonoid (w427199 D.n ℝ)} (cl : IsClosed (C : Set (w427199 D.n ℝ))) (m1 : w093127 τ ∈ C)
    (w066881 : ∀ γ ∈ D.w499190 M, w656176 ℝ γ ∈ C) : w997872 D ⊆ C := by
  obtain ⟨-, -, -, w969539, -⟩ := gp D
  obtain ⟨c, hc⟩ : ∃ c : Submodule ℝ (w295602 D.n ℝ), ∀ v, v ∈ c ↔ ∀ t : ℝ, exp (t • ad D.L ℝ v) ∈ C :=
    ⟨⟨⟨⟨{v | ∀ t : ℝ, exp (t • ad D.L ℝ v) ∈ C}, fun a b t => by
      rw [w512220, smul_add]; exact w930828 cl (fun s => by rw [smul_smul]; exact a _) fun s => by rw [smul_smul]; exact b _⟩,
      fun t => by simpa [w611040] using one_mem C⟩, fun s v a t => by rw [w758509, smul_smul]; exact a _⟩, fun _ => Iff.rfl⟩
  have id := w084346 D M ℝ M0 (w608183.w123324.w597550 sp) c fun γ m v a => (hc _).2 fun t => by
    have := mul_mem (mul_mem (w066881 γ m) ((hc v).1 a t)) (w066881 _ (inv_mem m))
    rwa [← inv_eq_right_inv (w619373 γ).1, ← Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ (w619373 γ).1), inv_eq_right_inv (w619373 γ).1,
      mul_smul_comm, smul_mul_assoc, ← w490301 (((w229411 D M).1 γ).1 m).1] at this
  suffices top : c = ⊤ from w341265 gp cl fun v => by simpa using (hc v).1 (top.ge trivial) 1
  obtain ⟨o, w802905, w538570⟩ := w373250 (K := ℝ) D.mem
  have w354858 : ∀ v, ∀ b ∈ o c, ad D.L ℝ v *ᵥ b ∈ o c := fun v b m => (w802905 _ _).2 fun w a =>
    neg_eq_zero.1 ((w519622 v w b).symm.trans ((w802905 _ _).1 m _ (id v w a)))
  have w732350 : ∀ b ∈ c, b ∈ o c → b = 0 := fun b m m' => by_contra fun n => (D.mem.2.dotProduct_mulVec_pos n).ne' (by
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, (w802905 _ _).1 (by
      rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact add_mem m' (Submodule.smul_mem _ _ (w354858 _ _ (w354858 _ _ m')))) b m, neg_zero])
  have cm : ∀ u ∈ c, ∀ b ∈ o c, Commute (ad D.L ℝ u) (ad D.L ℝ b) := fun u m b m' => sub_eq_zero.1 (by
    rw [← w343292, w732350 _ (by rw [w605519]; exact neg_mem (id b u m)) (w354858 u b m'), w611040])
  have w283547 : ∀ V, (∀ b ∈ o V, b = 0) → V = ⊤ := fun V h => eq_top_iff.2 fun v _ => w538570 V ▸ (w802905 _ _).2 fun b m => by rw [h b m, zero_dotProduct]
  obtain ⟨P, hP⟩ : ∃ P : w295602 D.n ℝ →ₗ[ℝ] w295602 D.n ℝ, ∀ v, P v ∈ o c ∧ v - P v ∈ c := by
    have := w283547 (o c ⊔ c) fun b m => w732350 b (w538570 c ▸ (w802905 _ _).2 fun w a => (w802905 _ _).1 m w (Submodule.mem_sup_left a))
      ((w802905 _ _).2 fun w a => (w802905 _ _).1 m w (Submodule.mem_sup_right a))
    obtain ⟨R, e⟩ := ((o c).subtype.coprod c.subtype).exists_rightInverse_of_surjective (by
      rwa [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype])
    exact ⟨(o c).subtype ∘ₗ LinearMap.fst _ _ _ ∘ₗ R, fun v => ⟨(R v).1.2,
      Set.mem_of_eq_of_mem (sub_eq_of_eq_add' (LinearMap.congr_fun e v).symm) (R v).2.2⟩⟩
  have a : w954675 D.L (w093127 τ) := w381899 iso.2.2
  have i := mul_nonsing_inv (w093127 τ) ((isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (w984431 iso).1.1))
  obtain ⟨N', w986297⟩ := w597661 a i hx fx
  have w894543 : (w093127 τ)⁻¹ ∈ C := cl.mem_of_tendsto (one_mul (w093127 τ)⁻¹ ▸ w986297.mul_const _) (.of_forall fun k => by
    rw [pow_succ, mul_assoc, i, mul_one]; exact pow_mem m1 _)
  have ap : ∀ k : ℕ, ∃ j : ℕ, ∃ v ∈ Metric.ball (0 : w295602 D.n ℝ) (1 / (k + 1)), exp (ad D.L ℝ v) = w093127 τ ^ (j + 1) := fun k =>
    (((tendsto_nhdsWithin_iff (s := {g | N.v298013 D g})).2 ⟨w986297, .of_forall fun k => ⟨isUnit_det_of_right_inverse (pow_mul_pow_eq_one _ i), E.w590302.w011938 a _⟩⟩).eventually
      (w969539 _ (Metric.ball_mem_nhds _ Nat.one_div_pos_of_nat))).exists.elim fun j h => ⟨_, h⟩
  choose j v v1 v2 using ap
  obtain ⟨k, z⟩ : ∃ k, P (v k) = 0 := by
    by_contra! n
    have w731930 : Tendsto (fun k => ‖P (v k)‖) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((P.continuous_of_finiteDimensional.tendsto 0).comp (squeeze_zero_norm (fun k => (mem_ball_zero_iff.1 (v1 k)).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)).norm, .of_forall fun k => norm_pos_iff.2 (n k)⟩
    obtain ⟨w, w247127, φ, w097175, t⟩ := (isCompact_sphere (0 : w295602 D.n ℝ) 1).tendsto_subseq (x := fun k => ‖P (v k)‖⁻¹ • P (v k)) fun k =>
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (n k))
    refine Metric.ne_of_mem_sphere w247127 one_ne_zero (w732350 w ((hc w).2 (w097975 cl (x := fun k => ad D.L ℝ (P (v (φ k)))) (fun k => ?_)
      (tendsto_inv_nhdsGT_zero.comp (w731930.comp w097175.tendsto_atTop)) ((((w447472 D.L ℝ).continuous_of_finiteDimensional.tendsto w).comp t).congr
        fun k => w758509 _ _))) ((o c).closed_of_finiteDimensional.mem_of_tendsto t (.of_forall fun k => (o c).smul_mem _ (hP _).1)))
    have u := (hc _).1 (hP (v (φ k))).2
    have q : Commute (ad D.L ℝ (v (φ k) - P (v (φ k)))) (ad D.L ℝ (v (φ k))) := by
      simpa [← w512220] using (Commute.refl _).add_right (cm _ (hP (v (φ k))).2 _ (hP (v (φ k))).1)
    have p1 := mul_mem (u (-1)) (pow_mem m1 (j (φ k) + 1))
    have p2 := mul_mem (u 1) (pow_mem w894543 (j (φ k) + 1))
    rw [← v2, neg_one_smul, ← Matrix.exp_add_of_commute _ _ q.neg_left, w550753, neg_sub, sub_add_cancel] at p1
    rw [inv_pow', ← v2, ← Matrix.exp_neg, one_smul, ← Matrix.exp_add_of_commute _ _ q.neg_right, w550753, ← sub_eq_add_neg,
      sub_sub_cancel_left] at p2
    exact ⟨p1, p2⟩
  have w590779 : ∀ b ∈ o c, w343542 (τ ^ (j k + 1)) *ᵥ b = b := fun b m => w304938 D.mem (by
    rw [show w343542 (τ ^ (j k + 1)) = exp (ad D.L ℝ (v k)) from (map_pow (E.w590302.v083616 ℝ) τ _).trans (v2 k).symm, (w206903 _).w819044 (w755093 _),
      (cm _ (by simpa [z] using (hP (v k)).2) b m).exp_left.eq, mul_assoc, w755093, mul_one])
  obtain h | h := sp.2 (Submodule.span ℚ {y | ∃ b ∈ o c, ∃ φ : ℝ →ₗ[ℚ] ℚ, y = φ ∘ b}) fun y w m => by
    refine (Submodule.span_le (p := Submodule.comap (ad D.L ℚ y).mulVecLin
      (Submodule.span ℚ {y | ∃ b ∈ o c, ∃ φ : ℝ →ₗ[ℚ] ℚ, y = φ ∘ b}))).2 ?_ m
    rintro _ ⟨b, m, φ, rfl⟩
    exact Submodule.subset_span ⟨_, w354858 (w729349 y) b m, φ, by rw [w691207, w717446]; rfl⟩
  · exact w283547 c fun b m => (w934931 (U := ⊥) (W := ⊥)).2 (fun y e => by rw [show y = 0 from e]; exact _root_.funext fun _ => Rat.cast_zero)
      (w990276.2 fun φ => h.le (Submodule.subset_span ⟨b, m, φ, rfl⟩))
  refine (w086941 (isOfFinOrder_iff_pow_eq_one.2 ⟨_, (j k).succ_pos, mulVec_injective (_root_.funext fun y => ?_)⟩)).elim
  refine (Submodule.span_le (p := LinearMap.eqLocus (τ ^ (j k + 1)).mulVecLin (1 : w427199 D.n ℚ).mulVecLin)).2 ?_ (h.ge (x := y) trivial)
  rintro _ ⟨b, m, φ, rfl⟩
  exact (w717446 φ _ b).symm.trans (by rw [w590779 b m]; exact (one_mulVec _).symm)
theorem w283685 : w734377 := by
  intro gp w084346 D M τ sp M0 iso ⟨_, hx, fx⟩ w086941
  have m := Submonoid.subset_closure (s := insert τ (w277309 '' D.w499190 M))
  generalize Submonoid.closure (insert τ (w277309 '' D.w499190 M)) = S at m ⊢
  have e : ((S.map (E.w590302.v083616 ℝ)).topologicalClosure : Set (w427199 D.n ℝ)) = closure (w093127 '' S) := congrArg closure (Submonoid.coe_map _ _)
  rw [← e]
  exact w883230 gp w084346 sp M0 iso hx fx w086941 (Submonoid.isClosed_topologicalClosure _) (e.ge (subset_closure ⟨_, m (Set.mem_insert _ _), rfl⟩))
    fun γ g => e.ge (subset_closure ⟨_, m (Set.mem_insert_of_mem _ ⟨γ, g, rfl⟩), E.w541783.w877267 γ⟩)

end w581521.w926680.M
