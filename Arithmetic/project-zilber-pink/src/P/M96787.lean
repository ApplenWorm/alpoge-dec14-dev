import P.M53171

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w763171
open Matrix w581521.L
open NormedSpace (exp)
variable {n : ℕ} {Q T : w427199 n ℝ} {L : w148367 n} {y b : w295602 n ℝ}
theorem w746645 (A : w427199 n ℝ) : ∃ K, 0 < K ∧ ∀ x, ‖A *ᵥ x‖ ≤ K * ‖x‖ := A.mulVecLin.toContinuousLinearMap.bound
theorem w719382 (h : Q.PosDef) : ∃ R, 0 < R ∧ ∀ v, ‖v‖ ^ 2 ≤ R * (v ⬝ᵥ Q *ᵥ v) := by
  obtain ⟨R, w669257, hR⟩ := (w115587 h 1 (S := {x | x ⬝ᵥ Q *ᵥ x ≤ 1}) (isClosed_le (by fun_prop) continuous_const)
    fun _ => id).isBounded.exists_pos_norm_le
  refine ⟨R ^ 2, by positivity, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | d
  · simp
  have p : 0 < v ⬝ᵥ Q *ᵥ v := h.dotProduct_mulVec_pos d
  have s := Real.sqrt_pos.2 p
  have := hR ((√(v ⬝ᵥ Q *ᵥ v))⁻¹ • v) (by
    rw [Set.mem_setOf_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt p.le,
      smul_eq_mul, inv_mul_cancel₀ p.ne'])
  rw [norm_smul, norm_inv, Real.norm_of_nonneg s.le, inv_mul_le_iff₀ s] at this
  have := pow_le_pow_left₀ (norm_nonneg v) this 2
  rwa [mul_pow, Real.sq_sqrt p.le, mul_comm] at this
theorem w526999 (c : w609625 Q T) (f : ℝ → ℝ) (y : w295602 n ℝ) : (c.F f *ᵥ y) ⬝ᵥ Q *ᵥ c.F f *ᵥ y = y ⬝ᵥ Q *ᵥ c.F (f * f) *ᵥ y := by
  rw [map_mul, mulVec_mulVec y Q (_ * _), ← mul_assoc, ← c.sym, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y,
    vecMul_transpose]
theorem w775374 (c : w609625 Q T) {f g : ℝ → ℝ} {r s : ℝ} (h : ∀ a ∈ c.s, r * f a < s * g a) (y : w295602 n ℝ) :
    r * y ⬝ᵥ Q *ᵥ c.F f *ᵥ y ≤ s * y ⬝ᵥ Q *ᵥ c.F g *ᵥ y := by
  have : 0 ≤ y ⬝ᵥ _ := (c.pos (s • g - r • f) fun a m => sub_pos.2 (h a m)).posSemidef.dotProduct_mulVec_nonneg y
  rwa [← mulVec_mulVec, map_sub, map_smul, map_smul, sub_mulVec, smul_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, mulVec_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, sub_nonneg] at this
theorem w404721 (L : w148367 n) (y : w295602 n ℝ) : ∃ ε, 0 < ε ∧ ∀ e, e ≠ 0 → ad L ℝ (v054026 L y e) *ᵥ e = e → ε ≤ ‖e‖ := by
  have c : Continuous fun e => (1 - ad L ℝ (v054026 L y e)).det := by unfold v054026; fun_prop
  obtain ⟨ε, e0, k⟩ := Metric.eventually_nhds_iff.1 ((c.continuousAt (x := 0)).eventually_ne (y := 0) (by simp [v054026, w611040]))
  exact ⟨ε, e0, fun e d s => not_lt.1 fun l => d (eq_zero_of_mulVec_eq_zero (k (by rwa [dist_zero_right])) (by
    rw [sub_mulVec, s, one_mulVec, sub_self]))⟩
theorem w883674 (h : y ∈ w715738 L) : ∃ C, 0 < C ∧ ∀ x ∈ v202846 L y, ‖x‖ ≤ C * -(y ⬝ᵥ w825663 L ℝ *ᵥ x) := by
  obtain ⟨R, w669257, hR⟩ := w719382 (w396750 h)
  obtain ⟨ε, e0, he⟩ := w404721 L y
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ (y ≠ 0 → δ ≤ ‖y‖) := by
    rcases eq_or_ne y 0 with d | d
    exacts [⟨ε, e0, le_rfl, fun k => (k d).elim⟩, ⟨_, lt_min e0 (norm_pos_iff.2 d), min_le_left _ _, fun _ => min_le_right _ _⟩]
  refine ⟨2 * R / δ, by positivity, fun x m => ?_⟩
  rw [(w062206 h).1] at m
  obtain ⟨b, m, rfl⟩ := m
  obtain ⟨Y, p, e, -⟩ := w858976 h m
  rcases eq_or_ne y 0 with d | d
  · rw [e, d]; simp
  obtain ⟨c⟩ := w240553 (w396750 h) (p.sym h)
  obtain ⟨t, t1, o, k⟩ := spec h p c
  obtain ⟨μ, m0, m1, w066881⟩ : ∃ μ, 0 ≤ μ ∧ (∀ a : t, |a.1| ≤ μ) ∧ δ ≤ ‖c.E μ *ᵥ y‖ := by
    rcases t.eq_empty_or_nonempty with rfl | q
    · refine ⟨0, le_rfl, by simp, (d2 d).trans_eq (congrArg _ (c.w859079 ?_).symm)⟩
      rw [k.trans (Finset.sum_of_isEmpty _), w611040, zero_mulVec, zero_smul]
    · have := t1 _ (t.max'_mem q)
      exact ⟨_, this.1.le, fun a => (abs_of_pos (t1 _ a.2).1).trans_le (t.le_max' _ a.2),
        d1.trans (he _ this.2 (o.v452230 ⟨_, t.max'_mem q⟩))⟩
  have w := Real.exp_pos μ
  have h2 := w775374 c (f := Real.exp * Real.exp) (g := Real.exp) (r := 1) (s := 2 * Real.exp μ) (fun a q => by
    obtain ⟨v, d, s⟩ := c.w648953 a q
    have := Real.exp_le_exp.2 (o.le h Subtype.val m0 m1 ((congrArg (ad L ℝ · *ᵥ v) k).symm.trans s) d)
    have := Real.exp_pos a
    rw [Pi.mul_apply]
    nlinarith) y
  obtain ⟨g, g1, g2⟩ : ∃ g : ℝ → ℝ, c.E μ = c.F g ∧ ∀ a, Real.exp μ * (g * g) a < 2 * Real.exp a := ⟨_, rfl, fun a => by
    have := Real.exp_pos a
    by_cases q : a = μ <;> simp [q] <;> linarith⟩
  have h4 := w775374 c (fun a _ => g2 a) y
  rw [← w526999] at h2 h4
  have h1 := hR (c.F Real.exp *ᵥ y)
  have h3 := (pow_le_pow_left₀ d0.le w066881 2).trans (hR _)
  have : -(y ⬝ᵥ w825663 L ℝ *ᵥ c.F Real.exp *ᵥ y) = y ⬝ᵥ w814766 L y *ᵥ c.F Real.exp *ᵥ y := by
    generalize c.F Real.exp *ᵥ y = x
    rw [w814766, ← w220697 h, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec y (_)ᵀ, vecMul_transpose, w805931]
  rw [e, (w623490 c).1, this, div_mul_eq_mul_div, le_div_iff₀ d0]
  rw [← g1] at h4
  generalize y ⬝ᵥ w814766 L y *ᵥ c.F Real.exp *ᵥ y = P at h2 h4 ⊢
  have h5 : Real.exp μ * δ ^ 2 ≤ 2 * R * P := by
    linarith [mul_le_mul_of_nonneg_left h3 w.le, mul_le_mul_of_nonneg_left h4 w669257.le]
  have w911673 : 0 ≤ 2 * R * P := le_trans (by positivity) h5
  have h7 : ‖c.F Real.exp *ᵥ y‖ ^ 2 ≤ 2 * R * P * Real.exp μ := by linarith [mul_le_mul_of_nonneg_left h2 w669257.le]
  refine (sq_le_sq₀ (by positivity) w911673).1 ?_
  linarith [mul_le_mul_of_nonneg_left h5 w911673, mul_le_mul_of_nonneg_right h7 (sq_nonneg δ)]
theorem w421220 : w453409 := fun D => by
  obtain ⟨C, C0, h⟩ := w883674 D.mem
  obtain ⟨K, K0, k⟩ := w746645 (w825663 D.L ℝ)
  obtain ⟨N, hN⟩ : ∃ N, N = (D.n * K + 1) * C := ⟨_, rfl⟩
  refine ⟨fun i => round (N * D.y₀ i), fun x m => ?_⟩
  have := Finset.sum_le_card_nsmul Finset.univ (fun i => (round (N * D.y₀ i) - N * D.y₀ i) *
      (w825663 D.L ℝ *ᵥ x) i) (K * ‖x‖) fun i _ => (le_abs_self _).trans (by
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
      ((norm_le_pi_norm (w825663 D.L ℝ *ᵥ x) i).trans (k x)))
  have h' := mul_le_mul_of_nonneg_left (h x m) (show 0 ≤ D.n * K + 1 by positivity)
  rw [← mul_assoc, ← hN] at h'
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, Finset.card_fin, nsmul_eq_mul] at this
  simp only [v027078, dotProduct, w729349, w684624, Rat.cast_intCast] at h' ⊢
  linarith
theorem w823485 (h : y ∈ w715738 L) (p : w728383 L y b) {B : ℝ} (k : ∀ r : ℝ, ‖exp (ad L ℝ (r • b)) *ᵥ y‖ ≤ B) : b = 0 := by
  obtain ⟨c⟩ := w240553 (w396750 h) (p.sym h)
  obtain ⟨t, t1, -, e⟩ := spec h p c
  refine e.trans (Finset.sum_eq_zero fun a _ => False.elim ?_)
  obtain ⟨a0, d⟩ := t1 _ a.2
  obtain ⟨K, K0, hK⟩ := w746645 (c.E a)
  obtain ⟨u, hu⟩ : ∃ u, u = K * B / ‖c.E a *ᵥ y‖ := ⟨_, rfl⟩
  have := (hK _).trans (mul_le_mul_of_nonneg_left (k (u / a)) K0.le)
  rw [w758509, show (u / a) • ad L ℝ b = c.F ((u / a) • id) by rw [map_smul, c.id], c.exp, mulVec_mulVec,
    show c.E a * c.F _ = c.F _ * c.E a from ((Commute.all _ _).map c.F).eq, ← mulVec_mulVec, c.v987712 (c.w335017 a y), norm_smul,
    ← le_div_iff₀ (norm_pos_iff.2 d), ← hu] at this
  simp only [Function.comp, Pi.smul_apply, id, smul_eq_mul, div_mul_cancel₀ _ a0.ne', Real.norm_eq_abs, Real.abs_exp] at this
  linarith [Real.add_one_le_exp u]
theorem v379739 : v999912 := by
  intro D t U y N v ht h pj
  have w855738 := w630102 (pj.2 t).2
  rw [show w729349 ((N : ℚ) • w684624 t - w684624 (v *ᵥ t)) = (N : ℝ) • w729349 (w684624 t) - w729349 (w684624 (v *ᵥ t)) from funext fun i => by simp [w729349]] at w855738
  simp only [sub_dotProduct, smul_dotProduct, sub_eq_zero, smul_eq_mul] at w855738
  generalize w729349 (w684624 t) = T at ht w855738
  obtain ⟨f, hf⟩ : ∃ f : w295602 D.n ℝ →L[ℝ] ℝ, ∀ x, T ⬝ᵥ w825663 D.L ℝ *ᵥ x = f x :=
    ⟨(toBilin' (w825663 D.L ℝ) T).toContinuousLinearMap, fun _ => (toBilin'_apply' _ _ _).symm⟩
  simp only [v027078, hf] at ht w855738
  have cl : IsClosed (D.v460018 U y) := (w062206 D.mem).2.inter
    ((w398963 U).closed_of_finiteDimensional.preimage (continuous_sub_right y))
  have w580876 : y ∈ Metric.closedBall 0 (-f y) ∩ D.v460018 U y := ⟨mem_closedBall_zero_iff.2 (ht y h.1), h.1, by simp⟩
  obtain ⟨z, ⟨-, hz⟩, w544947⟩ := ((isCompact_closedBall 0 (-f y)).inter_right cl).exists_isMaxOn ⟨y, w580876⟩ f.continuous.continuousOn
  have nz := w021238 h hz
  replace w544947 : ∀ x ∈ D.v460018 U z, f x ≤ f z := fun x m => by
    by_cases b : ‖x‖ ≤ -f y
    · exact w544947 ⟨mem_closedBall_zero_iff.2 b, m.1, by simpa using add_mem m.2 hz.2⟩
    · exact (neg_le_neg_iff.1 ((not_le.1 b).le.trans (ht x m.1))).trans (w544947 w580876)
  refine ⟨z, hz, (pj.2 t).1, fun a ha e => ?_⟩
  have sU := w663332 (pj.2 t).1
  replace e := (w412362 (L := D.L) _ _).trans ((congrArg w729349 e).trans (funext fun _ => Rat.cast_zero : w729349 0 = 0))
  generalize w729349 (w684624 (v *ᵥ t)) = s at w855738 sU e
  have w846178 : ad D.L ℝ z *ᵥ s = 0 := w585499 nz _ (w922871 nz.2.2 s sU) fun Y m => by
    obtain ⟨F, w459039, w367924⟩ := w775315 (w447472 D.L ℝ) 0 z
    have d1 : HasDerivAt (fun r : ℝ => r • Y) Y 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
    have d2 := (f.hasFDerivAt.comp _ w367924.hasFDerivAt).comp_hasDerivAt_of_eq 0 d1 (zero_smul ℝ Y).symm
    have := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun r => by
      simpa only [Function.comp, ← w945512, zero_smul, w611040, zero_mulVec, add_zero, NormedSpace.exp_zero, one_mulVec] using
        w544947 _ (w320161 nz ((w398963 U).smul_mem r m))) d2
    rw [ContinuousLinearMap.comp_apply, w459039, zero_mulVec, zero_add, ← w945512] at this
    rw [w519622, w605519, mulVec_neg, dotProduct_neg, neg_neg, ← w855738 _ (w088957 nz m), this, mul_zero]
  have bs : ad D.L ℝ (ad D.L ℝ z *ᵥ w729349 a) *ᵥ s = 0 := by
    rw [w343292, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e, w846178, mulVec_zero, mulVec_zero, sub_zero]
  refine w823485 (w915505 hz.1) (w383314 (w915505 hz.1) _) (B := -f z) fun r => ?_
  have m := w320161 nz ((w398963 U).smul_mem r (nz.2.2 a ha))
  have k : ∀ w, ad D.L ℝ (r • ad D.L ℝ z *ᵥ w729349 a) *ᵥ w ∈ LinearMap.ker (toBilin' (w825663 D.L ℝ) s) := fun w =>
    (toBilin'_apply' _ _ _).trans (by rw [← neg_eq_zero, ← w519622, w758509, smul_mulVec, bs, smul_zero, zero_dotProduct])
  have := (w855738 _ m.2).trans ((toBilin'_apply' _ _ _).symm.trans (w179394 (fun w _ => k w) (k z)))
  rw [mul_eq_zero, map_sub, sub_eq_zero] at this
  exact (ht _ m.1).trans_eq (congrArg _ (this.resolve_left (Nat.cast_ne_zero.2 pj.1.ne')))

end w581521.w234091.w763171
