import P.M02080
import P.M18356
import P.M37943

set_option autoImplicit false
noncomputable section
namespace w228282.w139439
open Filter Topology Matrix Complex w810138 w228282.w642562
open w810138.w468798 (w541248 sym w074208 w177209 w624951)
open w810138.w527224 (w590911 w488775)
open w810138.w527224.R (w809892)
variable {g r M m G : ℕ}

def w574846 (G : ℕ) : w541248 G →L[ℂ] Fin G → Fin G → ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v i j => sym v i j
    map_add' := fun v w => funext₂ fun i j => by
      simp only [sym, of_apply, Pi.add_apply]; split_ifs <;> rfl
    map_smul' := fun c v => funext₂ fun i j => by
      simp only [sym, of_apply, Pi.smul_apply]; split_ifs <;> rfl }

theorem w865497 (v : w541248 G) (i j) : AnalyticAt ℂ (fun v => sym v i j) v :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((w574846 G).analyticAt v) i) j

theorem w136856 {G' : ℕ} (f : Fin G' → Fin G) : Continuous fun v : w541248 G => w074208 ((sym v).submatrix f f) :=
  continuous_pi fun _ => continuous_iff_continuousAt.2 fun v => (w865497 v _ _).continuousAt

theorem w672237 (w079641 : v972529) (w066881 : w867821) (w894543 : w907858) {γ : w467740 (g + r)} (hγ : w419489 γ) {T} (h : T ∈ w982834 g r) :
    (den γ.1 T).det ≠ 0 ∧ v089970 γ.1 T ∈ w982834 g r ∧ (∃ γ₀ : w467740 g, v918804 (v089970 γ.1 T) = v089970 γ₀.1 (v918804 T)) ∧
      ∀ i j, (w833695 (v089970 γ.1 T) i j).im = (w833695 T i j).im := by
  obtain ⟨a1, -, a2, -⟩ := w066881 g r
  obtain ⟨w747348, w583709, w462446, -⟩ := w894543 g r
  obtain ⟨p, γ₀, -, -, e, -⟩ := a2 γ hγ
  obtain ⟨α, hα, b, c, hc, e'⟩ := ((a1 ℚ).1 _).1 p
  obtain rfl : v886128 γ₀.1 = α := by rw [← ((a1 ℚ).2.2 α hα b c).1, ← e', e]; rfl
  have k := (w583709 _ h.2 (w340883 T) _ (w747348 T h).2.1).2.2.2.2 _ hα b c hc
  rw [show v749107 (submatrix T _ _) _ _ = T from (w747348 T h).1, ← e', ← (w079641 _).1, ← (w079641 _).1] at k
  obtain ⟨c1, c2, -, w915672, -⟩ := w583709 _ (w994896.w093076 w079641 γ₀ h.2).1 (toR (v886128 γ₀.1) * w340883 T + w343542 b) (w833695 T + v708981 (w343542 c +
    (2 : ℝ)⁻¹ • w601501 (w343542 b) (toR (v886128 γ₀.1) * w340883 T))) ((w747348 T h).2.1.add (((hc.map _).add (IsSymm.smul (by
      simp [IsSymm, w601501, transpose_sub, transpose_mul, Matrix.mul_assoc, neg_add_eq_sub]) _)).map _))
  rw [← k] at c1 c2 w915672
  exact ⟨by rw [w462446 γ hγ, ← e]; exact (((w079641 g).2.1 γ₀).2 _ h.2).1, c1, ⟨γ₀, c2⟩, fun i j => by simp [w915672, v708981]⟩

theorem w317477 (w079641 : v972529) (w367541 : w468798.w153466) (w030712 : w468798.w710860) (w066881 : w867821) (w894543 : w907858) (w747348 : w971503) {𝒯} (b : w521616 g r M 𝒯) :
    w055914 (w457624 g r M) {v | sym v ∈ w982834 g r} fun v => w228282.co M (sym v) := by
  have w464246 : AnalyticOnNhd ℂ (fun v => w228282.co M (sym v)) {v : w541248 (g + r) | sym v ∈ w982834 g r} := fun v w573381 =>
    analyticAt_pi_iff.2 fun k => (((w747348 g r).1 _ w573381).2.2.1 _).comp_of_eq ((w574846 _).analyticAt v) rfl
  have cs := fun v => ((w367541 (g + r)).2.1 v).1
  have w419095 := fun v => ((w367541 (g + r)).2.1 v).2
  refine ⟨?_, w464246, fun v w573381 h => ((b.off _ w573381).2 none).elim fun c hc => hc (congrFun h _), fun γ hγ v w573381 => ?_,
    fun v w573381 v' hv' p => (b.sep _ w573381 _ hv' p).imp fun γ h => ⟨h.1, (cs v').symm.trans (congrArg w074208 h.2)⟩,
    fun v w573381 w s e => (cs w).symm.trans (congrArg w074208 (b.w729444 _ w573381 _ s (w419095 w) fun k => ?_)), ?_⟩
  · convert (w030712 g).1.preimage (w136856 (Fin.castAdd r)) using 1
    ext v
    simp only [Set.mem_preimage, w624951, w982834, Set.mem_ofPred_eq, w419095, true_and, w809892 ((w419095 v).submatrix _)]
  · obtain ⟨p, q⟩ := (b.mem γ).1 hγ
    obtain ⟨a1, a2, -⟩ := w672237 w079641 w066881 w894543 p w573381
    simp only [Set.mem_ofPred_eq, w177209, w809892 a2.1]
    exact ⟨a1, a2, q _ w573381⟩
  · have := (hasDerivAt_pi.1 ((w464246 v w573381).differentiableAt.hasFDerivAt.hasLineDerivAt w) k).deriv
    simp only [show ∀ t : ℂ, sym (v + t • w) = sym v + t • sym w from fun t =>
      ((w574846 _).map_add _ _).trans (congrArg _ ((w574846 _).map_smul t w)), e] at this
    exact this
  · rintro v w573381 _ ⟨s, s0, rfl⟩
    obtain ⟨⟨U, hU, h1⟩, h2⟩ := b.off _ w573381
    choose c hc using h2
    obtain ⟨K, w456038, w475049, w303567⟩ := local_compact_nhds (eventually_all.2 fun k : {k // w228282.co M (sym v) k ≠ 0} =>
      (continuousAt_apply k.1 (s • w228282.co M (sym v))).eventually_ne (mul_ne_zero s0 k.2))
    obtain ⟨K', a1, a2, a3⟩ := b.proper K w303567 fun x hx => ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun c hc =>
      w475049 hx ⟨_, Finset.prod_ne_zero_iff.1 h1 c hc⟩⟩, fun o => ⟨c o, w475049 hx ⟨_, hc o⟩⟩⟩
    refine ⟨w074208 '' K', Set.forall_mem_image.2 fun T hT => show sym (w074208 T) ∈ _ from (w809892 (a1 hT).1).symm ▸ a1 hT,
      a2.image (continuous_pi fun p => by unfold w074208; fun_prop), mem_of_superset w456038 ?_⟩
    rintro _ hy v' hv' ⟨t, -, rfl⟩
    obtain ⟨γ, hγ, T, hT, e⟩ := a3 _ hv' t hy
    exact ⟨γ, hγ, _, ⟨T, hT, rfl⟩, by rw [w177209, w809892 (a1 hT).1, ← e, cs]⟩

def v463679 (v : Bool → w541248 (g + r)) : w541248 (w354531 g r) := w074208 (w228578 (sym (v false)) (sym (v true)))

theorem w484582 (w367541 : w468798.w153466) (v : Bool → w541248 (g + r)) : sym (v463679 v) = w228578 (sym (v false)) (sym (v true)) :=
  w809892 ((IsSymm.fromBlocks ((w367541 _).2.1 _).2 transpose_zero ((w367541 _).2.1 _).2).submatrix _)

theorem w630246 (w367541 : w468798.w153466) (v : Bool → w541248 (g + r)) (j) : w210497 j (v463679 v) = sym (v j) := by
  rw [w210497, w484582 w367541]
  ext a b
  cases j <;> simp [w899098, w228578]

theorem w535672 (v : Bool → w541248 (g + r)) : AnalyticAt ℂ v463679 v := analyticAt_pi_iff.2 fun p => by
  have := fun j a b => (w865497 (v j) a b).comp_of_eq (analyticAt_pi_iff.1 (analyticAt_id (z := v)) j) rfl
  change AnalyticAt ℂ (fun v : Bool → w541248 (g + r) => fromBlocks (sym (v false)) 0 0 (sym (v true))
    ((w573246 g r g r).symm p.1.1) ((w573246 g r g r).symm p.1.2)) v
  generalize (w573246 g r g r).symm p.1.1 = a, (w573246 g r g r).symm p.1.2 = b
  cases a <;> cases b
  exacts [this _ _ _, analyticAt_const, analyticAt_const, this _ _ _]

theorem w510501 {N : ℕ} {A B : v460876 (g + r) ℤ} (h : w217070 N (w496204 A B) 1) :
    w217070 N (w769232 A) 1 ∧ w217070 N (w769232 B) 1 := by
  let e : w613553 (g + r) ⊕ w613553 (g + r) ≃ w613553 (w354531 g r) :=
    (Equiv.sumSumSumComm _ _ _ _).trans ((w573246 g r g r).sumCongr (w573246 g r g r))
  have k : ∀ i j, (N : ℤ) ∣ fromBlocks A 0 0 B i j - fromBlocks 1 0 0 1 i j := fun i j => by
    have : (N : ℤ) ∣ fromBlocks A 0 0 B (e.symm (e i)) (e.symm (e j)) - (1 : v460876 _ ℤ).submatrix e e i j := h _ _
    rwa [e.symm_apply_apply, e.symm_apply_apply, submatrix_one_equiv, ← fromBlocks_one] at this
  rw [← submatrix_one (α := ℤ) _ (Sum.map_injective.2 ⟨Fin.castAdd_injective g r, Fin.castAdd_injective g r⟩)]
  exact ⟨fun i j => k (.inl _) (.inl _), fun i j => k (.inr _) (.inr _)⟩

theorem w263080 (w079641 : v972529) (w367541 : w468798.w153466) (w066881 : w867821) (w894543 : w907858) (w021248 : w363719) {Γ : Subgroup (w467740 (g + r))}
    (h : ∀ γ ∈ Γ, w419489 γ) : ∃ φ : (Bool → Γ) →* w467740 (w354531 g r), Function.Injective φ ∧
      (∀ γ, (φ γ).1 = w496204 (γ false).1.1 (γ true).1.1) ∧ ∀ γ (v : Bool → w541248 (g + r)), (∀ j, sym (v j) ∈ w982834 g r) →
        (den (φ γ).1 (sym (v463679 v))).det ≠ 0 ∧ w177209 (φ γ) (v463679 v) = v463679 fun j => w177209 (γ j) (v j) := by
  choose δ d1 d2 d3 using fun γ : Bool → Γ => (w021248 g r g r).2.1 _ _ (h _ (γ false).2) (h _ (γ true).2)
  refine ⟨MonoidHom.mk' δ fun a b => Subtype.ext ?_, fun a b e => ?_, d2, fun γ v w573381 => ⟨?_, ?_⟩⟩
  · change _ = (δ a).1 * (δ b).1
    simp only [d2, w496204, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
    rfl
  · have := fromBlocks_inj.1 ((reindex _ _).injective ((d2 a).symm.trans ((congrArg Subtype.val e).trans (d2 b))))
    exact funext fun j => Subtype.ext (Subtype.ext (j.rec this.1 this.2.2.2))
  · rw [w484582 w367541]
    exact (w672237 w079641 w066881 w894543 (d1 γ) (((w021248 g r g r).1 _ _).1.2 ⟨w573381 _, w573381 _⟩)).1
  · have := fun j => w809892 (w672237 w079641 w066881 w894543 (h _ (γ j).2) (w573381 j)).2.1.1
    simp only [w177209, w484582 w367541, MonoidHom.mk'_apply, d3 γ _ (w573381 _) _ (w573381 _)]
    simp only [v463679, this]

theorem w609506 {𝒯} (b : w521616 g r M 𝒯) (hT : ∀ U ∈ 𝒯, U.card = 4 ^ g) : ∃ C : ℕ, ∀ T ∈ w982834 g r,
    ∀ (P : w247873 g r M → Prop) (β : ℝ), 1 ≤ β → (∃ U ∈ 𝒯, ∀ c ∈ U, P (none, c)) → (∀ o, ∃ c, P (o, c)) →
    (∀ c, P c → ∀ c', ‖w228282.co M T c'‖ ≤ Real.exp β * ‖w228282.co M T c‖) → ∀ i j, |(w833695 T i j).im| ≤ C * β := by
  obtain ⟨C, H⟩ := b.w609506
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨k * 4 ^ g, fun T h P β hβ ⟨U, hU, h1⟩ h2 h3 i j => ?_⟩
  replace h3 := fun c hc => (pi_norm_le_iff_of_nonneg (by positivity)).2 (h3 c hc)
  have e := le_self_pow₀ (Real.one_le_exp (zero_le_one.trans hβ)) (show 4 ^ g ≠ 0 by positivity)
  refine (H T h U hU (Real.exp β ^ 4 ^ g) (le_trans (by linarith [Real.add_one_le_exp β]) e) ?_
    (fun o => (h2 o).elim fun c hc => (h3 _ hc).trans (mul_le_mul e (norm_le_pi_norm (fun c => w228282.co M T (o, c)) c)
      (norm_nonneg _) (by positivity))) i j).trans ?_
  · rw [← hT U hU, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c hc => h3 _ (h1 c hc)
  · rw [Real.log_pow, Real.log_exp, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem v585129 {A : Matrix (Fin r) (Fin r) ℝ} (h : A.IsSymm) {b t : ℝ} (hb : ∀ i j, |A i j| ≤ b) (ht : r * b < t) :
    (A + t • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  refine .of_dotProduct_mulVec_pos (h.add (isSymm_one.smul t)) fun x hx => ?_
  have h1 : 0 < x ⬝ᵥ x := dotProduct_star_self_pos_iff.2 hx
  have h2 : -(r * b * (x ⬝ᵥ x)) ≤ x ⬝ᵥ A *ᵥ x := by
    have : -(r * b * (x ⬝ᵥ x)) = ∑ i, ∑ j, (-(b / 2) * (x i * x i) + -(b / 2) * (x j * x j)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, dotProduct]
      ring
    rw [this]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    obtain ⟨a1, a2⟩ := abs_le.1 (hb i j)
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sq_nonneg (x i + x j)), mul_nonneg (sub_nonneg.2 a2) (sq_nonneg (x i - x j))]
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_pos (sub_pos.2 ht) h1]

theorem v022429 {I : w611616 g r M m} {C X : ℕ} {t} {s : Fin m → ℂ} (h : Is I C X s t) (hC : 0 < C) (hz : s I.z ≠ 0) {β : ℝ}
    (hβ : 0 ≤ β) (hs : ∀ i, ‖s i‖ ≤ Real.exp β) (j : Bool) : ∃ (U : Finset (w247873 g r M)) (μ : ℝ), w161086 U ∧ 0 ≤ μ ∧
      (∀ c ∈ U, s (cond j I.u' I.u c) ≠ 0 ∧ -((Fintype.card (w247873 g r M) + 1) * β + μ / C) ≤
        Real.log ‖s (cond j I.u' I.u c)‖ + μ * (v821038 c.1 ⬝ᵥ v821038 c.1 : ℚ) ∧ -((Fintype.card (w247873 g r M) + 1) * β +
          X * |Real.log ‖s I.z‖|) ≤ Real.log ‖s (cond j I.u' I.u c)‖) ∧ ∀ c, s (cond j I.u' I.u c) ≠ 0 →
      Real.log ‖s (cond j I.u' I.u c)‖ + μ * (v821038 c.1 ⬝ᵥ v821038 c.1 : ℚ) ≤ (Fintype.card (w247873 g r M) + 1) * β + μ / C := by
  classical
  have l : ∀ i, s i ≠ 0 → Real.log ‖s i‖ ≤ β := fun i h => (Real.log_le_iff_le_exp (norm_pos_iff.2 h)).2 (hs i)
  have lm : ∀ {a b : ℂ}, a ≠ 0 → b ≠ 0 → Real.log ‖a * b‖ = Real.log ‖a‖ + Real.log ‖b‖ := fun a b => by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 a) (norm_ne_zero_iff.2 b)]
  have K := mul_nonneg (Fintype.card (w247873 g r M)).cast_nonneg hβ
  have K' := mul_nonneg X.cast_nonneg (abs_nonneg (Real.log ‖s I.z‖))
  obtain ⟨U, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · obtain ⟨i, e⟩ : ∃ i, s i * ∏ c ∈ U, s (cond j I.u' I.u c) = 1 := j.rec ⟨_, h.2.1⟩ ⟨_, h.2.2.1⟩
    have n := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one e)
    refine ⟨U, 0, h.1, le_rfl, fun c hc => ⟨n c hc, ?_⟩, fun c hc => by linarith [l _ hc, zero_div (C : ℝ)]⟩
    have e1 := lm (left_ne_zero_of_mul_eq_one e) (right_ne_zero_of_mul_eq_one e)
    rw [e, norm_one, Real.log_one, norm_prod, Real.log_prod fun c hc => norm_ne_zero_iff.2 (n c hc),
      ← Finset.add_sum_erase _ _ hc] at e1
    have e2 := ((Finset.sum_le_card_nsmul (U.erase c) _ _ fun c hc => l _ (n c (Finset.mem_of_mem_erase hc))).trans
      (nsmul_le_nsmul_left hβ (Finset.card_le_univ _))).trans_eq (nsmul_eq_mul _ _)
    constructor <;> linarith [l _ (left_ne_zero_of_mul_eq_one e), zero_div (C : ℝ)]
  · obtain ⟨-, h1, hX, -, h2, h3, h4, ⟨U, h5, w911673⟩, -, N, h7⟩ := h
    simp only [show ∀ c, s (cond j I.u' I.u c) = s (I.u c) from fun c => j.rec rfl (h2 c)]
    have a1 : (1 : ℝ) ≤ a (none, c₁) := Nat.one_le_cast.2 h1
    have k : ∀ c ∉ Z, s (I.u c) ≠ 0 ∧ |a (none, c₁) * Real.log ‖s (I.u c)‖ - a c * Real.log ‖s I.z‖| ≤ β :=
      fun c hc => by
        obtain ⟨e1, e2⟩ := h4 c hc
        have n1 := left_ne_zero_of_mul_eq_one e2
        have w570428 := right_ne_zero_of_mul_eq_one e2
        have w694113 := lm (pow_ne_zero (a c) hz) n1
        have w033666 := lm n1 w570428
        rw [← e1, norm_pow, norm_pow, Real.log_pow, Real.log_pow] at w694113
        rw [e2, norm_one, Real.log_one] at w033666
        exact ⟨ne_zero_pow h1.ne' (e1 ▸ mul_ne_zero (pow_ne_zero _ hz) n1),
          abs_le.2 ⟨by linarith [l _ w570428], by linarith [l _ n1]⟩⟩
    have d := fun c (hc : c ∈ U) => Finset.disjoint_left.1 w911673 hc
    obtain z | z := le_total 0 (Real.log ‖s I.z‖)
    · refine ⟨U, 0, h5, le_rfl, fun c hc => ⟨(k c (d c hc)).1, ?_⟩, fun c hc => by linarith [l _ hc, zero_div (C : ℝ)]⟩
      have := le_of_mul_le_mul_left (a := (a (none, c₁) : ℝ)) (b := -β) (c := Real.log ‖s (I.u c)‖) (by
        nlinarith [(abs_le.1 (k c (d c hc)).2).1, mul_nonneg (a c).cast_nonneg z]) (by linarith)
      constructor <;> linarith [zero_div (C : ℝ)]
    · have C0 : (0 : ℝ) < C := Nat.cast_pos.2 hC
      have k' : ∀ c ∉ Z, |Real.log ‖s (I.u c)‖ + N * -Real.log ‖s I.z‖ * (v821038 c.1 ⬝ᵥ v821038 c.1 : ℚ)| ≤
          β + N * -Real.log ‖s I.z‖ / C := fun c hc => by
        have e : |(a c : ℝ) - N * a (none, c₁) * (v821038 c.1 ⬝ᵥ v821038 c.1 : ℚ)| ≤ N / C :=
          (le_div_iff₀' C0).2 (by exact_mod_cast h7 c hc)
        refine (le_mul_of_one_le_left (abs_nonneg _) (a1.trans (le_abs_self _))).trans ?_
        refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (k c hc).2 (((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right e (abs_nonneg _))).trans_eq (by rw [abs_of_nonpos z, div_mul_eq_mul_div]))))
        rw [← abs_mul]
        congr 1
        ring
      exact ⟨U, _, h5, mul_nonneg N.cast_nonneg (neg_nonneg.2 z), fun c hc => ⟨(k c (d c hc)).1, by
        linarith [(abs_le.1 (k' c (d c hc))).1], le_trans (by linarith) (le_of_mul_le_mul_left
          (a := (a (none, c₁) : ℝ)) (b := -(β + X * |Real.log ‖s I.z‖|)) (by
            have := mul_le_mul_of_nonpos_right (Nat.cast_le.2 (hX c)) z
            have := mul_nonneg (sub_nonneg.2 a1) (add_nonneg hβ K')
            rw [abs_of_nonpos z] at this ⊢
            linarith [(abs_le.1 (k c (d c hc)).2).1]) (by linarith))⟩, fun c hc => by linarith [(abs_le.1 (k' c fun h => hc (h3 c h))).2]⟩

theorem v746011 (w894543 : w907858) (w747348 : w971503) {𝒯} (b : w521616 g r M 𝒯) (hT : ∀ U, U ∈ 𝒯 ↔ w590911 U) : ∃ C C' : ℕ, 0 < C ∧
    ∀ (I : w611616 g r M m) X t (s : Fin m → ℂ) (β t' : ℝ) (j : Bool) c₀, ∀ T ∈ w982834 g r, Is I C X s t → s I.z ≠ 0 → 1 ≤ β →
      (∀ i, ‖s i‖ ≤ Real.exp β) → w228282.co M T c₀ ≠ 0 → F.v343061 (w228282.co M) c₀ T = s ∘ cond j I.u' I.u → C' * β ≤ t' →
      ((w833695 T).map im + t' • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  obtain ⟨C, H⟩ := w609506 b fun U hU => ((hT U).1 hU).1
  refine ⟨8 * (r * C) + 1, 2 * (r * C) * (Fintype.card (w247873 g r M) + 1) + 1, Nat.succ_pos _,
    fun I X t s β t' j c₀ T h hI hz hβ hs h0 e ht => ?_⟩
  obtain ⟨U, μ, ⟨⟨U₀, u1, w780697⟩, w991243⟩, hμ, u4, w801816⟩ := v022429 hI (Nat.succ_pos _) hz (zero_le_one.trans hβ) hs j
  have w419095 := ((w894543 g r).1 T h).2.1.add (isSymm_one.smul (-(Complex.I * (μ / Real.pi : ℝ))))
  obtain ⟨a1, a2, a3, w560602, -⟩ := (w894543 g r).2.1 (v918804 T) h.2 (w340883 T) _ w419095
  generalize v749107 _ _ _ = T' at a1 a2 a3 w560602
  have n : ∀ c, ‖w228282.co M T' c‖ = ‖w228282.co M T c₀‖ * (‖s (cond j I.u' I.u c)‖ *
      Real.exp (μ * (v821038 c.1 ⬝ᵥ v821038 c.1 : ℚ))) := fun c => by
    rw [← mul_assoc, ← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.v343061, mul_div_cancel₀ _ h0,
      (((w747348 g r).1 T h).2.2.2 M c).1, (((w747348 g r).1 T' a1).2.2.2 M c).1, a2, a3, w560602, add_mulVec, dotProduct_add,
      add_div, w994896.w958366, ← mul_assoc, norm_mul, w994896.w023310, smul_mulVec, one_mulVec, dotProduct_smul,
      show (fun j => (v821038 c.1 j : ℂ)) ⬝ᵥ (fun j => (v821038 c.1 j : ℂ)) = (((v821038 c.1 ⬝ᵥ v821038 c.1 : ℚ) : ℝ) : ℂ) by
        simp [dotProduct]]
    congr 2
    simp only [smul_eq_mul, neg_mul, mul_assoc, ← ofReal_mul, div_ofNat_im, neg_im, I_mul_im, ofReal_re]
    field_simp
  obtain ⟨γ, hγ⟩ : ∃ γ, (Fintype.card (w247873 g r M) + 1) * β + μ / (8 * (r * C) + 1 : ℕ) = γ := ⟨_, rfl⟩
  have q : 0 ≤ μ / (8 * (r * C) + 1 : ℕ) := by positivity
  have K := mul_nonneg (Fintype.card (w247873 g r M)).cast_nonneg (zero_le_one.trans hβ)
  have := v585129 (w419095.map im) (t := μ / Real.pi + t') (w560602 ▸ H T' a1 (· ∈ U) (γ + γ) (by linarith) ⟨U₀, (hT _).2 u1, w780697⟩ w991243
    fun c hc c' => by
      rw [n, n, mul_left_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases h' : s (cond j I.u' I.u c') = 0
      · rw [h', norm_zero, zero_mul]; positivity
      rw [← Real.exp_log (norm_pos_iff.2 h'), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1)]
      simp only [← Real.exp_add, Real.exp_le_exp]
      linarith [(u4 c hc).2.1, w801816 c' h']) (by
      have w087246 : μ / 4 ≤ μ / Real.pi := div_le_div_of_nonneg_left hμ Real.pi_pos Real.pi_le_four
      have w105579 := mul_div_cancel₀ μ (show ((8 * (r * C) + 1 : ℕ) : ℝ) ≠ 0 by positivity)
      rw [← hγ]
      generalize μ / (8 * (r * C) + 1 : ℕ) = y at q w105579
      push_cast at ht w105579
      linarith)
  convert this using 1
  ext a b
  simp only [Matrix.add_apply, map_apply, Matrix.smul_apply, one_apply, add_im]
  split_ifs <;> simp [-ofReal_div]

theorem both {𝒯} (b : w521616 g r M 𝒯) (hT : ∀ U, U ∈ 𝒯 ↔ w590911 U) : ∃ C' : ℝ,
    ∀ (I : w611616 g r M m) C X t (s : Fin m → ℂ) (β β' : ℝ) (j : Bool) c₀, ∀ T ∈ w982834 g r, Is I C X s t → 0 < C →
      s I.z ≠ 0 → 1 ≤ β → (∀ i, ‖s i‖ ≤ Real.exp β) → w228282.co M T c₀ ≠ 0 →
      F.v343061 (w228282.co M) c₀ T = s ∘ cond j I.u' I.u → |Real.log ‖s I.z‖| ≤ β' →
      ∀ i i', |(w833695 T i i').im| ≤ C' * (β + X * β') := by
  obtain ⟨C', H⟩ := w609506 b fun U hU => ((hT U).1 hU).1
  refine ⟨C' * (Fintype.card (w247873 g r M) + 2), fun I C X t s β β' j c₀ T h hI hC hz hβ hs h0 e hl => ?_⟩
  obtain ⟨U, μ, ⟨⟨U₀, u1, w780697⟩, w991243⟩, -, u4, -⟩ := v022429 hI hC hz (zero_le_one.trans hβ) hs j
  have n : ∀ c, ‖w228282.co M T c‖ = ‖w228282.co M T c₀‖ * ‖s (cond j I.u' I.u c)‖ := fun c => by
    rw [← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.v343061, mul_div_cancel₀ _ h0]
  have K := mul_nonneg (Fintype.card (w247873 g r M)).cast_nonneg (zero_le_one.trans hβ)
  have K1 := mul_le_mul_of_nonneg_left hl X.cast_nonneg
  have K2 := mul_nonneg X.cast_nonneg ((abs_nonneg _).trans hl)
  have w513889 := mul_nonneg (Fintype.card (w247873 g r M)).cast_nonneg K2
  rw [mul_assoc]
  refine H T h (· ∈ U) _ (by linarith) ⟨U₀, (hT _).2 u1, w780697⟩ w991243 fun c hc c' => ?_
  rw [n c, n c', mul_left_comm (Real.exp _), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left ((hs _).trans (Real.exp_le_exp.2 (by linarith [(u4 c hc).2.2])))
    (norm_nonneg _)

end w228282.w139439
