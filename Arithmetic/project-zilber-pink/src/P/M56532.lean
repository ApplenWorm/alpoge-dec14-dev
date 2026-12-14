import P.M71608

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.K
open Matrix MvPolynomial W Filter Topology

variable {D : w063846} {M w r Δ : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} {y : w295602 D.n ℝ} {β : Fin (v426578 D) → w295602 D.n ℂ}
  {cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ} {s : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ} (c : w688233 D β cd)
include c
theorem w688233.v807956 (h : ∀ j, D.w750543 (s · j)) (hy : y ∈ D.X) {l : ℂ} (w702372 : l ≠ 0) (h0 : v778588 D β s y ≠ 0) :
    ∃ T : ((Fin (v426578 D) → ℂ) × ℂ) ≃L[ℂ] (Fin (v426578 D + 1) → ℂ),
      HasStrictFDerivAt (fun q : (Fin (v426578 D) → ℂ) × ℂ => q.2 • s (v749107 D β q.1)) T.toContinuousLinearMap (cd y, l) := by
  have a : AnalyticAt ℂ (fun v => s (v749107 D β v)) (cd y) := analyticAt_pi_iff.2 fun j => c.w464246 (h j) _ (c.inv y hy).1
  obtain ⟨T, b, hT⟩ : ∃ T : ((Fin (v426578 D) → ℂ) × ℂ) →L[ℂ] (Fin (v426578 D + 1) → ℂ),
      HasStrictFDerivAt (fun q : (Fin (v426578 D) → ℂ) × ℂ => q.2 • s (v749107 D β q.1)) T (cd y, l) ∧
      ∀ q j, T q j = l * fderiv ℂ (fun v => s (v749107 D β v)) (cd y) q.1 j + q.2 * s (v749107 D β (cd y)) j :=
    ⟨_, (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := (cd y, l))).smul
      (HasStrictFDerivAt.comp (cd y, l) (f := Prod.fst) a.hasStrictFDerivAt hasStrictFDerivAt_fst), fun _ _ => rfl⟩
  refine ⟨(LinearMap.linearEquivOfInjective T.toLinearMap ((injective_iff_map_eq_zero _).2 fun q hq => ?_)
    (by simp)).toContinuousLinearEquiv, b.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)⟩
  have := (w616527 _ _).1 h0 q.2 (l • q.1) fun j => by
    have h1 := (hT q j).symm.trans (congrFun hq j)
    rw [(c.inv y hy).2] at h1
    rw [← c.w167990 h hy, map_smul, add_comm, mul_comm]
    exact h1
  exact Prod.ext ((smul_eq_zero.1 this.2).resolve_left w702372) this.1
theorem w688233.v602423 : IsOpenEmbedding fun p : D.X × ℂˣ => (cd p.1, (p.2 : ℂ)) := by
  let η : D.X ≃ₜ w131897 D β := ⟨⟨fun y => ⟨cd y, (c.inv y y.2).1⟩, fun v => ⟨v749107 D β v, (c.mem v v.2).1⟩,
    fun y => Subtype.ext (c.inv y y.2).2, fun v => Subtype.ext (c.mem v v.2).2⟩, c.cc.restrict.subtype_mk _,
    c.cp.restrict.subtype_mk _⟩
  exact (c.op.isOpenEmbedding_subtypeVal.comp η.isOpenEmbedding).prodMap Units.isOpenEmbedding_val
theorem w688233.w825404 (E : v200799 D M w z Δ) {γ : w473129 D.n} (hγ : γ ∈ D.w499190 M) : (∀ y ∈ D.X, D.w825404 (γ.1.map Int.cast) y ^ w ≠ 0) ∧
    Continuous fun y : D.X => D.w825404 (γ.1.map Int.cast) y ^ w := by
  have m := fun y (hy : y ∈ D.X) => w964983.P.w893910 (v783488.w851393.w206181 hγ) hy
  have e : ∀ y ∈ D.X, z (v089970 γ y) = D.w825404 (γ.1.map Int.cast) y ^ w • z y := fun y hy => funext fun i => (E.w357546 i).2 γ hγ y hy
  have zc := continuousOn_pi.2 fun i => c.v046139 (E.w357546 i).1.1
  have n : ∀ y : D.X, star (z y) ⬝ᵥ z y ≠ 0 := fun y h => w096560 E y.2 (by
    open ComplexOrder in exact dotProduct_star_self_eq_zero.1 h)
  refine ⟨fun y hy h => w096560 E (m y hy) (by rw [e y hy, h, zero_smul]), ((zc.restrict.star.dotProduct (zc.comp_continuous
    (continuous_const.matrix_mulVec continuous_subtype_val) fun y => m y y.2)).div (zc.restrict.star.dotProduct zc.restrict) n).congr
      fun y => ?_⟩
  show star (z y) ⬝ᵥ z (v089970 γ y) / (star (z y) ⬝ᵥ z y) = _
  rw [e y y.2, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ (n y)]
theorem w688233.v738330 (w511153 : w696546) (E : v200799 D M w z Δ) (fs : ∀ j, D.w387038 M w (s · j)) {m : ℕ} (m0 : 0 < m) {G : w295602 D.n ℝ → ℂ}
    (w605166 : D.w387038 M (w * m) G) (hG : w656015 M z m G) (w942977 : ∀ y ∈ D.X, v778588 D β s y = 0 → G y = 0)
    (H : MvPolynomial (Option (Fin (v426578 D + 1))) ℂ)
    (hH : ∀ y ∈ D.X, ∀ l : ℂ, eval (fun o : Option _ => o.elim (l ^ m * G y) (l • s y)) H = 0) {C : ℝ} (C0 : 0 ≤ C)
    (hC : ∀ y ∈ D.X, ‖z y‖ ≤ C * ‖s y‖) :
    IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) {x | eval (fun o : Option _ => o.elim 0 x) H ≠ 0} := by
  have hc : Continuous fun q : ℂ × (Fin (v426578 D + 1) → ℂ) => eval (fun o : Option _ => o.elim q.1 q.2) H :=
    H.continuous_eval.comp (continuous_pi fun o => by cases o <;> simp only [Option.elim] <;> fun_prop)
  have hc0 : Continuous fun x : Fin (v426578 D + 1) → ℂ => eval (fun o : Option _ => o.elim 0 x) H :=
    H.continuous_eval.comp (continuous_pi fun o => by cases o <;> simp only [Option.elim] <;> fun_prop)
  let g : D.w499190 M → D.X × ℂˣ → D.X × ℂˣ := fun γ p => (⟨v089970 γ.1 p.1, w964983.P.w893910 (v783488.w851393.w206181 γ.2) p.1.2⟩,
    p.2 * (Units.mk0 _ ((c.w825404 E γ.2).1 _ p.1.2))⁻¹)
  refine w511153 _ _ _ _ (Set.range g) ((Units.continuous_val.comp continuous_snd).smul
    ((continuousOn_pi.2 fun j => c.v046139 (fs j).1.1).restrict.comp continuous_fst))
    (isOpen_ne_fun hc0 continuous_const) ?_ ?_ fun b hb => ?_
  · have h1 : IsLocalHomeomorphOn (fun q : (Fin (v426578 D) → ℂ) × ℂ => q.2 • s (v749107 D β q.1))
        {q | ∃ y ∈ D.X, v778588 D β s y ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 = cd y} := by
      rintro ⟨_, l⟩ ⟨y, hy, h1, h2, rfl⟩
      obtain ⟨T, hT⟩ := c.v807956 (fun j => (fs j).1.1) hy h2 h1
      exact ⟨_, hT.mem_toOpenPartialHomeomorph_source, rfl⟩
    have h2 := h1.comp (s := (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) ⁻¹' {x | eval (fun o : Option _ => o.elim 0 x) H ≠ 0})
      c.v602423.isLocalHomeomorph.isLocalHomeomorphOn fun p hp => ⟨p.1, p.1.2, fun h => hp (by
        simpa [w942977 _ p.1.2 h] using hH _ p.1.2 p.2), p.2.ne_zero, rfl⟩
    convert h2 using 1
    exact funext fun p => by simp [(c.inv _ p.1.2).2]
  · rintro _ ⟨γ, rfl⟩
    refine ⟨((continuous_const.matrix_mulVec (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (continuous_snd.mul (Continuous.inv (Units.isEmbedding_val₀.continuous_iff.2 ((c.w825404 E γ.2).2.comp continuous_fst)))),
      fun p => funext fun j => ?_⟩
    have := (c.w825404 E γ.2).1 _ p.1.2
    simp only [g, Pi.smul_apply, smul_eq_mul, show s (v089970 γ.1 p.1) j = _ from (fs j).2 _ γ.2 _ p.1.2, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
  have h1 := (hc.continuousAt (x := (0, b))).eventually_ne hb
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨pa, a1, pb, a2, a3⟩ := h1
  obtain ⟨η, w512593, w560602⟩ := Metric.eventually_nhds_iff.1 a1
  generalize hR : C * (‖b‖ + 1) = R
  have w669257 : 0 ≤ R := by rw [← hR]; positivity
  obtain ⟨K, w456038, w475049, w303567⟩ := hG (η / (R ^ m + 1)) (by positivity)
  obtain ⟨δ, δ0, hδ⟩ := c.low E w456038 w475049
  obtain ⟨B, hB⟩ := w475049.exists_bound_of_continuousOn ((c.v046139 w605166.1.1).mono w456038)
  refine ⟨(Subtype.val ⁻¹' K) ×ˢ (Units.val ⁻¹' (Metric.closedBall 0 (R / δ) ∩ {l : ℂ | η ≤ ‖l‖ ^ m * B})),
    (IsInducing.subtypeVal.isCompact_preimage' w475049 (by simpa using w456038)).prod (Units.isOpenEmbedding_val.isInducing.isCompact_preimage'
      ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))) fun l hl =>
        ⟨Units.mk0 l (by rintro rfl; simpa [m0.ne', w512593.not_ge] using hl.2), rfl⟩), ?_⟩
  filter_upwards [a2, continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one ‖b‖)]
  rintro _ w747348 w583709 ⟨⟨y, hy⟩, l⟩ rfl
  have h2 : η ≤ ‖(l : ℂ) ^ m * G y‖ := not_lt.1 fun h => a3 (w560602 (by rwa [dist_zero_right])) w747348 (hH y hy l)
  have h3 : ‖(l : ℂ) • z y‖ ≤ R := by
    rw [norm_smul] at w583709 ⊢
    rw [← hR]
    exact (mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _)).trans (by rw [mul_left_comm]; gcongr)
  obtain ⟨γ, hγ, x, hx, rfl⟩ : y ∈ w059429 (D.w499190 M) K := by
    by_contra hn
    rw [norm_mul, norm_pow] at h2
    have h4 := h2.trans (mul_le_mul_of_nonneg_left (w303567 y ⟨hy, hn⟩) (by positivity))
    rw [mul_left_comm, ← mul_pow, ← norm_smul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h4
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 m]
  rw [w605166.2 γ hγ x (w456038 hx), pow_mul, ← mul_assoc, ← mul_pow, norm_mul, norm_pow] at h2
  rw [show z (v089970 γ x) = D.w825404 (γ.1.map Int.cast) x ^ w • z x from funext fun i => (E.w357546 i).2 γ hγ x (w456038 hx), smul_smul,
    norm_smul] at h3
  exact ⟨_, ⟨⟨γ, hγ⟩, rfl⟩, (⟨x, w456038 hx⟩, l * Units.mk0 _ ((c.w825404 E hγ).1 _ (w456038 hx))), ⟨hx, mem_closedBall_zero_iff.2
    ((le_div_iff₀ δ0).2 ((mul_le_mul_of_nonneg_left (hδ x hx) (norm_nonneg _)).trans h3)),
    h2.trans (mul_le_mul_of_nonneg_left (hB x hx) (by positivity))⟩, Prod.ext rfl (mul_inv_cancel_right _ _).symm⟩

end w581521.w632733.K
