import P.M94276
import P.M99357

set_option autoImplicit false
noncomputable section
namespace w399838.w764516
open w581521 w581521.L Matrix Complex Metric
open w209888.w417231 (v688623 w388355)
variable {D : w063846} {b : ℕ}

theorem w330117 (w774495 : 4 ≤ b) (l : D.n ≤ b) (h : ∀ y ∈ D.X, let T := b * (1 + ‖y‖) ^ 2
    (∀ x, ‖x‖ ^ 2 ≤ T * (x ⬝ᵥ D.w569409 y *ᵥ x)) ∧ ∀ i j, |D.w569409 y i j| ≤ T) (U y N v) (o : D.w496948 U y) (p : D.v547096 U N v) (i j) :
    |(v i j : ℝ)| ≤ N * (b * (1 + ‖y‖)) ^ b := by
  obtain ⟨h1, h2⟩ := h y o.1
  obtain ⟨m, z⟩ := p.2 (Pi.single j 1)
  have k := v286093.w211200 (toLinearMap₂' ℝ (w825663 D.L ℝ) (w729349 ((N : ℚ) • w684624 (Pi.single j 1) - w684624 (v *ᵥ Pi.single j 1)))) ⊥ (fun a ha => by
    rw [toLinearMap₂'_apply', v286093.w330584, z a ha]; simp) (v286093.w443828 o (v286093.w990276 m))
  have e : |(v i j : ℝ)| ≤ ‖w729349 (w684624 (v *ᵥ Pi.single j 1))‖ := le_of_eq_of_le (by simp [w729349, w684624]) (norm_le_pi_norm _ i)
  rw [toLinearMap₂'_apply', Submodule.mem_bot, ← neg_eq_zero, ← v286093.w928618, show w729349 ((N : ℚ) • w684624 (Pi.single j 1) -
    w684624 (v *ᵥ Pi.single j 1)) = Pi.single j (N : ℝ) - w729349 (w684624 (v *ᵥ Pi.single j 1)) from funext fun a => by
      by_cases c : a = j <;> simp [w729349, w684624, c], sub_dotProduct, single_dotProduct, sub_eq_zero] at k
  generalize w729349 (w684624 (v *ᵥ Pi.single j 1)) = w at k e
  have w747348 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (le_trans (by decide) w774495)
  have n : (D.n : ℝ) ≤ b ^ 2 := (Nat.cast_le.2 l).trans (le_self_pow₀ w747348 two_ne_zero)
  have q : D.n * (b * (1 + ‖y‖) ^ 2) ^ 2 ≤ (b * (1 + ‖y‖)) ^ b := ((mul_le_mul_of_nonneg_right n (by positivity)).trans_eq (by ring)).trans
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le w747348 (le_add_of_nonneg_right (norm_nonneg y))) w774495)
  have w744651 : 0 ≤ b * (1 + ‖y‖) ^ 2 := by positivity
  replace h1 := h1 w
  generalize b * (1 + ‖y‖) ^ 2 = T at h1 h2 q w744651
  have s : (D.w569409 y *ᵥ w) j ≤ D.n * (T * ‖w‖) := (Finset.sum_le_card_nsmul Finset.univ (fun a => D.w569409 y j a * w a) _ fun a _ =>
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul (h2 j a) (norm_le_pi_norm w a) (abs_nonneg _) w744651))).trans_eq (by simp)
  have t := h1.trans (mul_le_mul_of_nonneg_left (k.symm.trans_le (mul_le_mul_of_nonneg_left s N.cast_nonneg)) w744651)
  refine e.trans (le_trans (le_of_not_gt fun c => ?_) (mul_le_mul_of_nonneg_left q N.cast_nonneg))
  linarith [mul_pos (lt_of_le_of_lt (by positivity) c) (sub_pos.2 c)]

theorem w085426 {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (a : E →L[ℂ] V →L[ℂ] V) (F : V →L[ℂ] W) {e : E} {y : V} {x b : ℝ} (x1 : 1 ≤ x)
    (ha : ‖a‖ ≤ x) (he : ‖e‖ ≤ 1) (hF : ‖F‖ ≤ x) (hy : ‖y‖ ≤ x) (hb : 200 * x ^ 4 ≤ b) (z : a e y = 0) {q M : E → V →L[ℂ] V}
    (hq : ∀ g, q g = (2 : ℂ)⁻¹ • (I • 1 - a g)) (hM : ∀ g, M g = q g * a g * (q e * a e) + (1 - q g * a g) * (1 - q e * a e))
    (m1 : M e = 1) {Φ : E → W} (hΦ : ∀ g, Φ g = F (I • Ring.inverse (M g) (q g (a g y)))) : DifferentiableOn ℂ Φ (ball e b⁻¹) ∧
      (∀ g ∈ ball e b⁻¹, IsUnit (M g) ∧ ‖Φ g‖ ≤ b * ‖g - e‖) ∧ ∀ d, fderiv ℂ Φ e d = F (I • q e (a d y)) := by
  have w023185 : 1 ≤ x ^ 4 := one_le_pow₀ x1
  have w838305 : 1 ≤ x ^ 2 := one_le_pow₀ x1
  have w277002 : 0 < b := by linarith
  have n1 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have w015032 := a.differentiable
  have dq : Differentiable ℂ q := by rw [funext hq]; fun_prop
  have w069117 : Differentiable ℂ M := by rw [funext hM]; fun_prop
  have w747348 : ∀ g ∈ ball e 1, ‖q g‖ ≤ 2 * x ∧ ‖q g * a g‖ ≤ 4 * x ^ 2 ∧ ‖1 - q g * a g‖ ≤ 5 * x ^ 2 := fun g m => by
    have u : ‖a g‖ ≤ x * 2 := a.le_of_opNorm_le_of_le ha (by linarith [norm_sub_norm_le g e, mem_ball_iff_norm.1 m])
    have v : ‖q g‖ ≤ 2 * x := by
      have := norm_sub_le (I • (1 : V →L[ℂ] V)) (a g)
      rw [norm_smul, norm_I] at this
      rw [hq, norm_smul, norm_inv, Complex.norm_two]
      linarith
    have w : ‖q g * a g‖ ≤ 4 * x ^ 2 := (norm_mul_le_of_le v u).trans_eq (by ring)
    exact ⟨v, w, (norm_sub_le _ _).trans (by linarith)⟩
  have w583709 : ∀ g ∈ ball e b⁻¹, g ∈ ball e 1 ∧ ‖1 - M g‖ ≤ 2⁻¹ := fun g m => by
    have u := ball_subset_ball (inv_le_one_of_one_le₀ (by linarith)) m
    have o := w747348 e (mem_ball_self one_pos)
    have v := w209888.w417231.w488675 (B := 41 * x ^ 4) one_pos w069117.differentiableOn (fun g m => (congrArg _ (hM g)).trans_le ((norm_add_le_of_le
      (norm_mul_le_of_le (w747348 g m).2.1 o.2.1) (norm_mul_le_of_le (w747348 g m).2.2 o.2.2)).trans_eq (by ring))) u
    have w := mem_ball_iff_norm.1 m
    rw [← mul_one b⁻¹, lt_inv_mul_iff₀ w277002] at w
    rw [m1, norm_sub_rev (M g)] at v
    exact ⟨u, by linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (g - e))]⟩
  have w462446 : ∀ g ∈ ball e b⁻¹, IsUnit (M g) := fun g m =>
    sub_sub_cancel 1 (M g) ▸ isUnit_one_sub_of_norm_lt_one ((w583709 g m).2.trans_lt (by norm_num))
  have w849597 : ∀ g ∈ ball e b⁻¹, DifferentiableAt ℂ (fun g => F ∘L (I • (Ring.inverse (M g) * q g))) g := fun g m =>
    (differentiableAt_const F).clm_comp ((((w069117 g).inverse (w462446 g m)).mul (dq g)).const_smul I)
  have w322887 : Φ = fun g => (F ∘L (I • (Ring.inverse (M g) * q g))) (a.flip y g) := funext hΦ
  refine ⟨fun g m => w322887 ▸ ((w849597 g m).clm_apply (a.flip y).differentiableAt).differentiableWithinAt, fun g m => ⟨w462446 g m, ?_⟩, fun d => ?_⟩
  · have u : ‖Ring.inverse (M g)‖ ≤ 2 := by
      have := norm_add_le_of_le n1 (norm_mul_le_of_le (w583709 g m).2 (le_refl ‖Ring.inverse (M g)‖))
      rw [sub_mul, one_mul, Ring.mul_inverse_cancel _ (w462446 g m), add_sub_cancel] at this
      linarith
    have v := (a (g - e)).le_of_opNorm_le_of_le (a.le_of_opNorm_le ha (g - e)) hy
    rw [map_sub, _root_.sub_apply, z, sub_zero] at v
    have w := ContinuousLinearMap.le_of_opNorm_le_of_le _ u ((q g).le_of_opNorm_le_of_le (w747348 g (w583709 g m).1).1 v)
    rw [hΦ]
    refine (F.le_of_opNorm_le_of_le hF (le_of_eq_of_le (by rw [norm_smul, norm_I, one_mul]) w)).trans ?_
    linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (g - e)), mul_nonneg (zero_le_one.trans w023185) (norm_nonneg (g - e))]
  · rw [w322887, ((w849597 e (mem_ball_self (inv_pos.2 w277002))).hasFDerivAt.clm_apply (a.flip y).hasFDerivAt).fderiv]
    simp [z, m1]

theorem w387781 (c : v783488.w122178 D) {G : Matrix (Fin c.N) (Fin D.n) ℂ} {R R' X b : ℝ} (w823203 : 0 ≤ R) (w748634 : 0 ≤ R') (s : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ R)
    (w223984 : ‖v337716 D.y₀‖ ≤ R + 1) (w979360 : G * c.B = 1) (G2 : ∀ i j, ‖G i j‖ ≤ R') (hX : X = D.n * (D.n * R * (D.n * (R + 1))) + D.n * R' + (R + 1))
    (hb : 200 * X ^ 4 ≤ b) : ∃ (Φ : (Fin D.n → Fin D.n → ℂ) → Fin c.N → ℂ) (T : w295602 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ), 0 < b⁻¹ ∧ 0 < b ∧
    DifferentiableOn ℂ Φ (ball (v688623 1) b⁻¹) ∧ (∀ h ∈ ball (v688623 1) b⁻¹, ‖Φ h - c.cd D.y₀‖ ≤ b * ‖h - v688623 1‖) ∧
    (∀ Z, fderiv ℂ Φ (v688623 1) (v688623 (ad D.L ℂ Z)) = T Z ∧ c.B *ᵥ T Z = D.pm D.y₀ *ᵥ Z) ∧
    ∀ h, w964983.w379299 D h → v688623 (h.map ofReal) ∈ ball (v688623 1) b⁻¹ → c.pt (Φ (v688623 (h.map ofReal))) = h *ᵥ D.y₀ := by
  have m0 := w964983.P.w350410 (D := D)
  have t1 : (0 : ℝ) ≤ D.n * (D.n * R * (D.n * (R + 1))) := by positivity
  have t2 : (0 : ℝ) ≤ D.n * R' := by positivity
  have w214124 : 0 < X := by linarith
  have w277002 : 0 < b := lt_of_lt_of_le (by positivity) hb
  obtain ⟨f, hf⟩ : ∃ f : (Fin D.n → Fin D.n → ℂ) →ₗ[ℂ] w295602 D.n ℂ →ₗ[ℂ] w295602 D.n ℂ, ∀ g v, f g v = ad D.L ℂ (of g *ᵥ v337716 D.y₀) *ᵥ v :=
    ⟨toLin'.toLinearMap ∘ₗ w447472 D.L ℂ ∘ₗ LinearMap.applyₗ (v337716 D.y₀) ∘ₗ toLin'.toLinearMap ∘ₗ (ofLinearEquiv ℂ).toLinearMap, fun _ _ => rfl⟩
  have fb : ∀ g v, ‖f g v‖ ≤ X * ‖g‖ * ‖v‖ := fun g v => by
    have u := (w388355 (M := of g) (norm_nonneg g) (fun i j => (norm_le_pi_norm (g i) j).trans (norm_le_pi_norm g i)) _).trans
      (mul_le_mul_of_nonneg_left w223984 (by positivity))
    rw [hf]
    generalize of g *ᵥ v337716 D.y₀ = w at u
    have := w388355 (M := ad D.L ℂ w) (by positivity) (fun i j => le_of_eq_of_le (by
      simp [ad, Matrix.sum_apply, mulVec, dotProduct, mul_comm]) ((norm_le_pi_norm _ ()).trans ((w388355 (M := of fun _ k =>
        (D.L.c k i j : ℂ)) w823203 (fun _ k => (norm_intCast _).trans_le (s k i j)) w).trans
          (mul_le_mul_of_nonneg_left u (by positivity))))) v
    rw [Fintype.card_fin] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (show
      D.n * (D.n * R * (D.n * (R + 1))) ≤ (X : ℝ) by linarith) (norm_nonneg g))) (norm_nonneg v))
  obtain ⟨a, a1, a2⟩ : ∃ a : (Fin D.n → Fin D.n → ℂ) →L[ℂ] w295602 D.n ℂ →L[ℂ] w295602 D.n ℂ, ‖a‖ ≤ X ∧ ∀ g v,
      a (v688623 g) v = ad D.L ℂ (g *ᵥ v337716 D.y₀) *ᵥ v := ⟨f.mkContinuous₂ X fb, f.mkContinuous₂_norm_le w214124.le fb, fun g => hf _⟩
  obtain ⟨F, f1, f2⟩ : ∃ F : w295602 D.n ℂ →L[ℂ] Fin c.N → ℂ, ‖F‖ ≤ X ∧ ∀ v, F v = G *ᵥ v := ⟨_, G.mulVecLin.mkContinuous_norm_le w214124.le
    fun v => (w388355 w748634 G2 v).trans (mul_le_mul_of_nonneg_right (by rw [Fintype.card_fin]; linarith) (norm_nonneg v)), fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : _ → w295602 D.n ℂ →L[ℂ] w295602 D.n ℂ, ∀ g, q g = (2 : ℂ)⁻¹ • (I • 1 - a g) := ⟨_, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : _ → w295602 D.n ℂ →L[ℂ] w295602 D.n ℂ, ∀ g, M g = q g * a g * (q (v688623 1) * a (v688623 1)) +
    (1 - q g * a g) * (1 - q (v688623 1) * a (v688623 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → Fin c.N → ℂ, ∀ g, Φ g = F (I • Ring.inverse (M g) (q g (a g (v337716 D.y₀)))) := ⟨_, fun _ => rfl⟩
  have w087246 : ∀ g v, q g v = (2 : ℂ)⁻¹ • (I • v - a g v) := fun g v => by rw [hq]; rfl
  have e1 : (1 : w427199 D.n ℝ).map ofReal = 1 := Matrix.map_one _ ofReal_zero ofReal_one
  have p1 : ∀ (g : w427199 D.n ℝ) v, q (v688623 (g.map ofReal)) (a (v688623 (g.map ofReal)) v) = D.pm (g *ᵥ D.y₀) *ᵥ v := fun g v => by
    rw [w087246, a2, a2, ← w801708, w063846.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
  have p0 := p1 1
  rw [e1, one_mulVec] at p0
  have p2 : ∀ (g : w427199 D.n ℝ) v, M (v688623 (g.map ofReal)) v = (D.pm (g *ᵥ D.y₀) * D.pm D.y₀ + (1 - D.pm (g *ᵥ D.y₀)) * (1 - D.pm D.y₀)) *ᵥ v :=
    fun g v => by
      simp only [hM, _root_.add_apply, ContinuousLinearMap.mul_apply, _root_.sub_apply,
        ContinuousLinearMap.one_apply, p0, p1, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec]
  obtain ⟨d1, d2, d3⟩ := w085426 a F (e := v688623 1) (show (1 : ℝ) ≤ X by linarith) a1 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by rw [v688623, one_apply]; split_ifs <;> simp) f1 (by linarith) hb
    (by rw [a2, one_mulVec, w567354]) hq hM (ContinuousLinearMap.ext fun v => by
      rw [← e1, p2]
      simp only [add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, w234091.Ab.w232268 m0, ContinuousLinearMap.one_apply]
      abel) hΦ
  have w042049 : ∀ g : w427199 D.n ℝ, g *ᵥ D.y₀ ∈ D.X → v688623 (g.map ofReal) ∈ ball (v688623 1) (b : ℝ)⁻¹ → Φ (v688623 (g.map ofReal)) = c.cd (g *ᵥ D.y₀) :=
    fun g u m => by
      have k := fun w => (p2 g _).symm.trans (ContinuousLinearMap.ext_iff.1 (Ring.mul_inverse_cancel _ (d2 _ m).1) w)
      have i := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun w => ⟨_, k w⟩))
      rw [hΦ, p1, f2, ← one_mulVec (c.cd _), ← w979360, ← mulVec_mulVec, (c.bij.2 _ u).2.2]
      exact congrArg (fun w => G *ᵥ I • w) ((one_mulVec _).symm.trans ((congrArg (· *ᵥ _) i.symm).trans ((mulVec_mulVec _ _ _).symm.trans
        (congrArg _ (k _)))))
  have w182631 := w042049 1 (by rwa [one_mulVec]) (e1.symm ▸ mem_ball_self (inv_pos.2 w277002))
  have w682313 := (d2 _ (mem_ball_self (inv_pos.2 w277002))).2
  rw [e1, one_mulVec] at w182631
  rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, w182631] at w682313
  refine ⟨Φ, G.mulVecLin ∘ₗ (D.pm D.y₀).mulVecLin, inv_pos.2 w277002, w277002, d1, fun g m => by rw [w682313, sub_zero]; exact (d2 g m).2,
    fun Z => ⟨?_, ?_⟩, fun g r m => (congrArg c.pt (w042049 g (r.2 _ m0) m)).trans (c.bij.2 _ (r.2 _ m0)).2.1⟩
  · have j := congrArg (· *ᵥ Z) (w178239 D.mem)
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec] at j
    rw [d3, f2, w087246, a2, a2, one_mulVec, w605519 _ (v337716 D.y₀), w605519 Z, mulVec_neg, neg_neg, j, sub_neg_eq_add, smul_comm, smul_add, smul_smul,
      I_mul_I, neg_one_smul, neg_add_eq_sub]
    refine congrArg (G *ᵥ ·) ?_
    rw [mulVecLin_apply, w063846.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
  · obtain ⟨w, hw⟩ := v783488.w505966.v814383 c w764984 w926741 Z
    show c.B *ᵥ G *ᵥ D.pm D.y₀ *ᵥ Z = _
    rw [← hw, mulVec_mulVec w G, w979360, one_mulVec]

end w399838.w764516
