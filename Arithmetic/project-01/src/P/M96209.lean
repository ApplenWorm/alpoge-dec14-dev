import Mathlib
import P.M83831
import P.M51396
import P.M40516
import P.M13195
import P.M22227

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.GL.w720336

noncomputable section

open Filter Topology w211692.F w211692.GL

theorem w618743 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E →ₗ[ℂ] ℂ) {u : ℂ → E} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem w637508 {w417231 ℓ : ℕ} (j : Fin w417231) {u : ℂ → X w417231 ℓ} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := w618743 ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin w417231 → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this

theorem w162548 {σ : Type} {P : MvPolynomial σ ℂ} {a b : σ → ℂ}
    (h : ∀ i ∈ P.vars, a i = b i) : MvPolynomial.eval a P = MvPolynomial.eval b P := by
  show MvPolynomial.eval₂ (RingHom.id ℂ) a P = MvPolynomial.eval₂ (RingHom.id ℂ) b P
  apply MvPolynomial.eval₂_congr
  intro i c hi hc
  exact h i ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨c, MvPolynomial.mem_support_iff.2 hc, hi⟩)

theorem w579394 {φ : ℂ → ℂ} (hφ : ContinuousAt φ 0) {R : Set ℂ} (hR : R.Finite)
    (h : ∀ᶠ u in 𝓝 (0 : ℂ), φ u ∈ R) : ∀ᶠ u in 𝓝 (0 : ℂ), φ u = φ 0 := by
  have hc : IsClosed (R \ {φ 0}) := (hR.subset Set.sdiff_subset).isClosed
  have ho : (R \ {φ 0})ᶜ ∈ 𝓝 (φ 0) := hc.isOpen_compl.mem_nhds (by simp)
  filter_upwards [h, hφ.preimage_mem_nhds ho] with u h1 h2
  by_contra w713276
  exact h2 ⟨h1, w713276⟩

theorem w592557 {n : ℕ} (j : w932335 n) (c : w932335 n → ℂ) (P : MvPolynomial (w932335 n) ℂ) :
    (MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P).coeff (P.degreeOf j) = MvPolynomial.eval c (w735241 j P) := by
  have e1 : MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P = ∑ μ ∈ P.support, MvPolynomial.aeval (fun e => if e = j then
        (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e)) (MvPolynomial.monomial μ (P.coeff μ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [e1, Polynomial.finsetSum_coeff]
  unfold w735241
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h1 : ∏ i ∈ Finset.univ.erase j, (if i = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c i)) ^ μ i = Polynomial.C (∏ i ∈ Finset.univ.erase j, c i ^ μ i) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [if_neg (Finset.ne_of_mem_erase hi), map_pow]
  have h2 : ∏ i ∈ Finset.univ.erase j, c i ^ (Finsupp.update μ j 0) i =
      ∏ i ∈ Finset.univ.erase j, c i ^ μ i :=
    Finset.prod_congr rfl fun i hi => by rw [Finsupp.update_apply, if_neg (Finset.ne_of_mem_erase hi)]
  rw [h1, h2, if_pos rfl, Finsupp.update_apply, if_pos rfl, pow_zero, one_mul,
    Polynomial.algebraMap_eq, mul_left_comm, ← Polynomial.C_mul, mul_comm,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h : μ j = P.degreeOf j
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

end

end w211692.GL.w720336

namespace w211692.GL

noncomputable section

open Filter Topology w211692.F w211692.GL.w720336

theorem w245799 : w211692.GL.w172155 := by
  intro D T N S g Λ Pm w196953 hF
  obtain ⟨C, hz⟩ := hF.w232487
  filter_upwards [hF.encode, hz] with m w262127 w172296
  obtain ⟨w065344, w061356, hζ, -⟩ := w172296
  intro x hx y hy hy0 w000881 hnc hH
  have hx' : w196953.emb m x ∈ w196953.w715144 S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (w196953.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  choose H w152520 w189446 using hH
  have hA : ∀ᶠ s in 𝓝 (0 : ℂ), AnalyticAt ℂ y s := hy.eventually_analyticAt
  have hR : ∀ᶠ s in 𝓝 (0 : ℂ), w167221 D (w196953.w334975 m (y s)) (w196953.zeta m (y s)) := by
    filter_upwards [ht.eventually (w262127 _ hx'), w000881] with s h1 h2
    exact h1 h2.1 h2.2
  have w121660 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ p : w932335 D.n × w932335 D.n,
      MvPolynomial.eval ![w885293 (w196953.w334975 m (y s)) p.1, w885293 (w196953.w334975 m (y s)) p.2] (H p.1 p.2) = 0 :=
    Filter.eventually_all.2 fun p => w189446 p.1 p.2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and (hR.and w121660))
  have w713276 : ∃ s ∈ Metric.ball (0 : ℂ) ε, w196953.zeta m (y s) ≠ x.1 := by
    by_contra hcon
    push Not at hcon
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, hcon⟩)
  obtain ⟨s0, hs0, w709825⟩ := w713276
  have w967578 : 0 < ε / 2 := by linarith
  set r : ℂ := ((ε / 2 : ℝ) : ℂ) with hr
  have hrn : ‖r‖ = ε / 2 := by rw [hr, Complex.norm_real, Real.norm_of_nonneg w967578.le]
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hrn
    linarith
  have hmem : ∀ w ∈ Metric.ball (0 : ℂ) 2, r * w ∈ Metric.ball (0 : ℂ) ε := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, hrn]
    nlinarith [norm_nonneg w]
  have hyA : ∀ w ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ (fun w => y (r * w)) w := fun w hw =>
    AnalyticAt.comp (g := y) (f := fun w => r * w) (hball _ (hmem w hw)).1
      (analyticAt_const.mul analyticAt_id)
  have w333658 : w196953.zeta m (y (r * 0)) = x.1 := by rw [mul_zero, hy0, hF.w782393 m x hx]
  refine ⟨fun w => w196953.w334975 m (y (r * w)), fun w => w196953.zeta m (y (r * w)), ?_, ?_, w333658, ?_, ?_, ?_⟩
  · intro i a b w hw
    have e : (fun w => w196953.w334975 m (y (r * w)) i a b) = fun w =>
        (w196953.w586492 m (i, a, b) : ℂ) + ((T m : ℝ) : ℂ) * (y (r * w)).1 (w196953.eg (i, a, b)) :=
      funext fun w => hF.w254282 m _ (i, a, b)
    rw [e]
    exact analyticAt_const.add (analyticAt_const.mul (w637508 _ (hyA w hw)))
  · intro i w hw
    have e : (fun w => w196953.zeta m (y (r * w)) i) = fun w => w065344 i + ((LinearMap.proj i).comp w061356) (y (r * w)) := by
      funext w
      rw [hζ]
      rfl
    rw [e]
    exact analyticAt_const.add (w618743 _ (hyA w hw))
  · refine ⟨s0 / r, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_div, hrn]
      rw [Metric.mem_ball, dist_zero_right] at hs0
      rw [div_lt_iff₀ w967578]
      linarith
    · show w196953.zeta m (y (r * (s0 / r))) ≠ w196953.zeta m (y (r * 0))
      rw [mul_div_cancel₀ _ hr0, w333658]
      exact w709825
  · intro w hw
    exact (hball _ (hmem w hw)).2.1
  · intro i i' a b a' b'
    exact ⟨H (i, a, b) (i', a', b'), w152520 _ _, fun w hw => (hball _ (hmem w hw)).2.2 ((i, a, b), (i', a', b'))⟩

end

end w211692.GL

namespace w211692.GL

noncomputable section

open Filter Topology w211692.F w211692.GL.w720336

theorem w265102 : w211692.GL.w907947 := by
  intro w394784 D T N S g Λ Pm w196953 k w759249 hT w829054 hF hLc S' hS' w886819 w169809
  set w847787 := Finset.univ.image w759249 with w632629
  have w126169 : ∀ᶠ m in w947202, ∀ j : w932335 D.n, j ∉ w847787 → ((Pm j m).vars ⊆ insert j w847787 ∧
      ∀ x ∈ S m, MvPolynomial.eval (w846751 (g m x)) (w735241 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ w847787
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := w886819
  obtain ⟨m, h1, h2, h3, h4, h5, w911673⟩ := ((w394784 D T N S g Λ Pm w196953 hF).and (w829054.and (w126169.and
    (w169809.and (hcard.and (w696905 D T N S g Λ Pm w196953 hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have w422418 := hS' m hx'
  unfold v514832.w715144 at w422418
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 w422418
  obtain ⟨y, hyA, hy0, w590547, w556797⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := w885293 (w196953.w334975 m (w196953.emb m x)) with hc
  have hcx : c = w846751 (g m x) := by rw [hc, hF.w281465 m x hx]; rfl
  have w191502 : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ w847787, w885293 (w196953.w334975 m (y u)) e = c e := by
    filter_upwards [w556797] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.w254282, hF.w254282]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have w023342 : ∀ e : w932335 D.n, ∀ᶠ u in 𝓝 (0 : ℂ), w885293 (w196953.w334975 m (y u)) e = c e := by
    intro e
    by_cases he : e ∈ w847787
    · exact w191502.mono fun u hu => hu e he
    · obtain ⟨w211270, hlc⟩ := h3 e he
      have w269405 := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with w880091
      have hQ : Q ≠ 0 := by
        intro h0
        apply w269405
        rw [← hcx, ← w592557, ← w880091, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => w885293 (w196953.w334975 m (y u)) e) 0 := by
        have : (fun u => w885293 (w196953.w334975 m (y u)) e) =
            fun u => (w196953.w586492 m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (w196953.eg e) :=
          funext fun u => hF.w254282 m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have w432456 : ∀ᶠ u in 𝓝 (0 : ℂ), w885293 (w196953.w334975 m (y u)) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [w556797, w191502] with u hu w513829
        obtain ⟨i0, w802658⟩ := hF.w674636 e
        have h0 : MvPolynomial.eval (w885293 (w196953.w334975 m (y u))) (Pm e m) = 0 := by
          rw [← w802658]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, w880091, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply w162548
        intro i hi
        rcases Finset.mem_insert.1 (w211270 hi) with h | h
        · subst h
          simp
        · by_cases w278394 : i = e
          · subst w278394
            simp
          · simp only [if_neg w278394, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (w513829 i h).symm
      have := w579394 hφc (Polynomial.finite_setOfPred_isRoot hQ) w432456
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have w783857 : ∀ᶠ u in 𝓝 (0 : ℂ), w196953.w334975 m (y u) = w196953.w334975 m (w196953.emb m x) := by
    filter_upwards [Filter.eventually_all.2 w023342] with u hu
    funext i
    ext a b
    exact hu (i, a, b)
  apply (h2 x hx).2
  refine h1 x hx y hyA hy0 ?_ ?_ ?_
  · exact w556797.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have w315725 := w911673 x hx y hyc hy0 ((w556797.and (w783857.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.w782393 m x hx]⟩)
    apply w590547
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => w196953.emb m x) w315725]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, w783857.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

end

end w211692.GL

namespace w211692.GL.w720336

noncomputable section

open Filter Topology w211692.F w211692.GL

theorem w694122 {n : ℕ} (j : w932335 n) {μ ν : w932335 n →₀ ℕ} (hj : μ j = ν j)
    (h : Finsupp.update μ j 0 = Finsupp.update ν j 0) : μ = ν := by
  ext i
  by_cases hi : i = j
  · subst hi
    exact hj
  · have := congrArg (fun f : w932335 n →₀ ℕ => f i) h
    simp only [Finsupp.update_apply, if_neg hi] at this
    exact this

theorem w558862 {n : ℕ} (j : w932335 n) {G : MvPolynomial (w932335 n) ℂ} (hG : G ≠ 0) :
    w735241 j G ≠ 0 := by
  have w713276 : G.support.Nonempty := MvPolynomial.support_nonempty.2 hG
  obtain ⟨w310890, hμ0, hsup⟩ := Finset.exists_mem_eq_sup G.support w713276 (fun μ => μ j)
  have hd : w310890 j = G.degreeOf j := by rw [MvPolynomial.degreeOf_eq_sup, hsup]
  have hmem : w310890 ∈ G.support.filter (fun μ => μ j = G.degreeOf j) := Finset.mem_filter.2 ⟨hμ0, hd⟩
  intro h0
  have hc := congrArg (fun q => q.coeff (Finsupp.update w310890 j 0)) h0
  unfold w735241 at hc
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single w310890, MvPolynomial.coeff_monomial, if_pos rfl,
    MvPolynomial.coeff_zero] at hc
  · exact (MvPolynomial.mem_support_iff.1 hμ0) hc
  · intro μ hμ hne'
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hne'
    refine w694122 j ?_ heq
    rw [(Finset.mem_filter.1 hμ).2, hd]
  · intro h
    exact absurd hmem h

theorem w083919 {n : ℕ} (j : w932335 n) (G : MvPolynomial (w932335 n) ℂ) :
    (w735241 j G).vars ⊆ G.vars.erase j := by
  unfold w735241
  refine (MvPolynomial.vars_sum_subset _ _).trans ?_
  refine Finset.biUnion_subset.2 fun μ hμ => ?_
  have hμs := (Finset.mem_filter.1 hμ).1
  by_cases hc : G.coeff μ = 0
  · rw [hc, map_zero]
    simp
  · rw [MvPolynomial.vars_monomial hc, Finsupp.support_update_zero]
    intro i hi
    rw [Finset.mem_erase] at hi ⊢
    exact ⟨hi.1, (MvPolynomial.mem_vars_iff_mem_support i).2 ⟨μ, hμs, hi.2⟩⟩

theorem w874593 {n : ℕ} (j : w932335 n) (G : MvPolynomial (w932335 n) ℂ) :
    (w735241 j G).totalDegree ≤ G.totalDegree := by
  unfold w735241
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun μ hμ => ?_)
  have hμs := (Finset.mem_filter.1 hμ).1
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have h1 := Finsupp.sum_update_add μ j 0 (fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)
  have h2 := MvPolynomial.le_totalDegree hμs
  show (Finsupp.update μ j 0).sum (fun _ e => e) ≤ _
  omega

end

end w211692.GL.w720336

namespace w211692.GL

noncomputable section

open Filter Topology w211692.F w211692.GL.w720336

theorem w455643 : w211692.GL.w215857 := by
  intro w742729 D T N S g k w847787 hT w829054 w886819 w403735 hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := w403735
  let w211949 : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j w847787 ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (w846751 (g m x)) G = 0
  let w141995 : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ := fun j m =>
    if h : j ∉ w847787 ∧ ∃ G, w211949 j m G then h.2.choose else 0
  have w723505 : ∀ j, j ∉ w847787 → ∀ᶠ m in w947202, w211949 j m (w141995 j m) := by
    intro j hj
    have w513829 : w933225 δ S g (insert j w847787) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine w513829.mono fun m hm => ?_
    have hh : j ∉ w847787 ∧ ∃ G, w211949 j m G := ⟨hj, hm⟩
    simp only [w141995, dif_pos hh]
    exact hh.2.choose_spec
  have w795580 : ∀ e m, (w141995 e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ w847787 ∧ ∃ G, w211949 e m G
    · simp only [w141995, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [w141995, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option (w932335 D.n) → w211555 (X D.n 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ w847787 →
        MvPolynomial.eval (w846751 (g m x)) (w735241 j (w141995 j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ w847787 ∧
        MvPolynomial.eval (w846751 (g m x)) (w735241 j (w141995 j m)) = 0
  have hcov : ∀ᶠ m in w947202, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ w847787 → MvPolynomial.eval (w846751 (g m x)) (w735241 j (w141995 j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, w456627, hF⟩ := w742729 (X D.n 0) T hT.1 S (Option (w932335 D.n)) F w886819 hcov
  refine ⟨S', hsub, w456627, ?_⟩
  cases o with
  | none =>
    right
    refine ⟨w141995, δ, hδ, w795580, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ w847787
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ w847787 ∧ ∃ G, w211949 e m G) := fun h => h.1 he
        simp only [w141995, dif_neg hh, map_zero]
      · exact (w723505 e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (w723505 j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ w847787
    · exfalso
      have w488389 : S' = fun _ => (∅ : Finset (X D.n 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [w488389] at w456627
      exact w276671 T hT.1 w456627
    · refine ⟨δ, (w723505 j hj).mono fun m hm => ?_⟩
      refine ⟨w735241 j (w141995 j m), w558862 j hm.1, ?_, (w874593 j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := w083919 j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

end

end w211692.GL

namespace w211692.GL.w720336

noncomputable section

open Filter Topology

theorem w239122 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    (P : MvPolynomial σ ℂ) {φ : E → σ → ℂ} {x : E} (hφ : ∀ i, AnalyticAt ℂ (fun v => φ v i) x) :
    AnalyticAt ℂ (fun v => MvPolynomial.eval (φ v) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hφ i)

def w085148 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} (φ : E → σ → ℂ)
    (x0 : E) : Ideal (MvPolynomial σ ℂ) where
  carrier := {F | ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0}
  zero_mem' := Filter.Eventually.of_forall fun v => by simp
  add_mem' := by
    intro F G hF hG
    filter_upwards [hF, hG] with v h1 h2
    simp [h1, h2]
  smul_mem' := by
    intro c F hF
    filter_upwards [hF] with v h1
    simp [h1]

theorem w406797 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    {φ : E → σ → ℂ} {x0 : E} {F : MvPolynomial σ ℂ} :
    F ∈ w085148 φ x0 ↔ ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0 := Iff.rfl

theorem w521381 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} [Finite σ]
    {φ : E → σ → ℂ} {x0 : E} (hφ : ∀ i, AnalyticAt ℂ (fun v => φ v i) x0) :
    (w085148 φ x0).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    rw [w406797] at h
    obtain ⟨v, w573381⟩ := h.exists
    simp at w573381
  · intro F G hFG
    rw [w406797] at hFG ⊢
    rw [w406797]
    have hA : ∀ᶠ v in 𝓝 x0, ∀ i, AnalyticAt ℂ (fun v => φ v i) v :=
      Filter.eventually_all.2 fun i => (hφ i).eventually_analyticAt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and hFG)
    have w109975 : Metric.ball x0 ε ∈ 𝓝 x0 := Metric.ball_mem_nhds x0 hε
    have w311479 : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) F) (Metric.ball x0 ε) :=
      fun v w573381 => w239122 F (hball v w573381).1
    have w633651 : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) G) (Metric.ball x0 ε) :=
      fun v w573381 => w239122 G (hball v w573381).1
    by_cases hF : ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0
    · exact Or.inl hF
    · right
      refine Filter.mem_of_superset w109975 fun v w573381 => ?_
      by_contra hG
      have w568790 : ∀ᶠ u in 𝓝 v, MvPolynomial.eval (φ u) G ≠ 0 :=
        (w633651 v w573381).continuousAt.eventually_ne hG
      have w599514 : (fun u => MvPolynomial.eval (φ u) F) =ᶠ[𝓝 v] 0 := by
        filter_upwards [w568790, Metric.isOpen_ball.mem_nhds w573381] with u h1 h2
        have h3 := (hball u h2).2
        rw [map_mul] at h3
        exact (mul_eq_zero.1 h3).resolve_right h1
      have w214820 := w311479.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball x0 ε).isPreconnected w573381 w599514
      exact hF (Filter.mem_of_superset w109975 fun u hu => w214820 hu)

theorem w184629 {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    {P Q : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPa : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, a s] P = 0)
    (hQb : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, b s] Q = 0) :
    ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![a s, b s] H = 0 := by
  by_contra hcon
  push Not at hcon
  let φ : ℂ → Fin 3 → ℂ := fun s => ![s, a s, b s]
  have hφ : ∀ i, AnalyticAt ℂ (fun s => φ s i) 0 := by
    intro i
    fin_cases i
    · exact analyticAt_id
    · exact ha
    · exact hb
  let I := w085148 φ 0
  have hIp : I.IsPrime := w521381 hφ
  let A := MvPolynomial (Fin 3) ℂ ⧸ I
  let mk : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I
  have w062960 : ∀ F, mk F = 0 ↔ F ∈ I := fun F => Ideal.Quotient.eq_zero_iff_mem
  have w730106 : ∀ F, MvPolynomial.aeval (fun i => mk (MvPolynomial.X i)) F = mk F := fun F =>
    (congrArg (fun ψ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A => ψ F) (MvPolynomial.aeval_unique mk)).symm
  have w994600 : ∀ (f : Fin 2 → Fin 3) (H : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.aeval (fun i => mk (MvPolynomial.X (f i))) H = mk (MvPolynomial.rename f H) := by
    intro f H
    rw [← w730106, MvPolynomial.aeval_rename]
    rfl
  let w118748 : A := mk (MvPolynomial.X 0)
  let α : A := mk (MvPolynomial.X 1)
  let β : A := mk (MvPolynomial.X 2)
  let M := AlgebraicIndependent.matroid ℂ A
  have w592256 : Transcendental ℂ w118748 := by
    rintro ⟨p, hp, hp0⟩
    apply hp
    have h1 : Polynomial.aeval w118748 p = mk (Polynomial.aeval (MvPolynomial.X 0) p) :=
      Polynomial.aeval_algHom_apply mk (MvPolynomial.X 0) p
    rw [h1, w062960, w406797] at hp0
    have h2 : ∀ s, MvPolynomial.eval (φ s) (Polynomial.aeval (MvPolynomial.X 0) p) = p.eval s := by
      intro s
      have h3 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℂ) (φ s)) (MvPolynomial.X 0) p
      rw [MvPolynomial.aeval_X] at h3
      show (MvPolynomial.aeval (R := ℂ) (φ s)) _ = _
      rw [← h3, Polynomial.coe_aeval_eq_eval]
      rfl
    have hpa : AnalyticOnNhd ℂ (fun s => p.eval s) Set.univ := fun s _ =>
      (Polynomial.differentiable p).analyticAt s
    have hz := hpa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) (hp0.mono fun s hs => by
        show Polynomial.eval s p = 0
        rw [← h2 s]
        exact hs)
    exact Polynomial.funext fun r => by simpa using hz (Set.mem_univ r)
  have w759975 : M.Indep {w118748} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_unique_type_iff).2 w592256
  have w005232 : ∀ (c : A) (j : Fin 3) (R : MvPolynomial (Fin 2) ℂ), c = mk (MvPolynomial.X j) → R ≠ 0 →
      (∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, φ s j] R = 0) → c ∈ M.closure {w118748} := by
    intro c j R hc hR w924505
    by_cases hcs : c = w118748
    · rw [hcs]
      exact M.subset_closure {w118748} (Set.subset_univ _) (Set.mem_singleton _)
    have hnot : ¬ AlgebraicIndepOn ℂ id (insert c {w118748}) := by
      intro w660186
      let gg : Fin 2 → (insert c {w118748} : Set A) := ![⟨w118748, by simp⟩, ⟨c, by simp⟩]
      have hgg : Function.Injective gg := by
        intro w674330 w399631 h
        fin_cases w674330 <;> fin_cases w399631
        · rfl
        · exact absurd (congrArg Subtype.val h).symm hcs
        · exact absurd (congrArg Subtype.val h) hcs
        · rfl
      have h2 := w660186.comp gg hgg
      have h3 : MvPolynomial.aeval ((fun x : (insert c {w118748} : Set A) => id (x : A)) ∘ gg) R = 0 := by
        have e : ((fun x : (insert c {w118748} : Set A) => id (x : A)) ∘ gg) =
            fun i => mk (MvPolynomial.X (![0, j] i)) := by
          funext i
          fin_cases i
          · rfl
          · exact hc
        rw [e, w994600, w062960, w406797]
        refine w924505.mono fun s hs => ?_
        rw [MvPolynomial.eval_rename]
        have e2 : φ s ∘ ![0, j] = ![s, φ s j] := by
          funext i
          fin_cases i <;> rfl
        rw [e2]
        exact hs
      exact hR ((algebraicIndependent_iff.1 h2) R h3)
    rw [AlgebraicIndepOn.insert_iff (by simpa using hcs)] at hnot
    have w789970 : IsAlgebraic (Algebra.adjoin ℂ (id '' {w118748})) c := by
      by_contra h
      exact hnot ⟨w759975, h⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    rw [Set.image_id] at w789970
    exact w789970
  have hα := w005232 α 1 P rfl hP (hPa.mono fun s hs => hs)
  have hβ := w005232 β 2 Q rfl hQ (hQb.mono fun s hs => hs)
  have w887369 : AlgebraicIndependent ℂ ![α, β] := by
    rw [algebraicIndependent_iff]
    intro H hH
    have e : ![α, β] = fun i => mk (MvPolynomial.X (![1, 2] i)) := by
      funext i
      fin_cases i <;> rfl
    rw [e, w994600, w062960, w406797] at hH
    by_contra w152520
    exact hcon H w152520 (hH.mono fun s hs => by
      rw [MvPolynomial.eval_rename] at hs
      have e2 : φ s ∘ ![1, 2] = ![a s, b s] := by
        funext i
        fin_cases i <;> rfl
      rw [e2] at hs
      exact fun h => h hs)
  have w713276 : α ≠ β := fun h => by
    have := w887369.injective (a₁ := 0) (a₂ := 1) (by simpa using h)
    exact absurd this (by decide)
  have hrange : Set.range ![α, β] = {α, β} := by
    ext c
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_insert_iff]
  have w336288 : M.Indep {α, β} := by
    rw [← hrange, AlgebraicIndependent.matroid_indep_iff]
    exact w887369.to_subtype_range
  have h1 : M.eRk {α, β} = 2 := by rw [w336288.eRk_eq_encard, Set.encard_pair w713276]
  have h2 : M.eRk {α, β} ≤ 1 := by
    calc M.eRk {α, β} ≤ M.eRk (M.closure {w118748}) :=
          M.eRk_mono (Set.pair_subset hα hβ)
      _ = M.eRk {w118748} := M.eRk_closure_eq _
      _ ≤ ({w118748} : Set A).encard := M.eRk_le_encard _
      _ = 1 := Set.encard_singleton _
  rw [h1] at h2
  exact absurd h2 (by decide)

end

end w211692.GL.w720336

namespace w211692.GL.w720336

noncomputable section

open Filter Topology w211692.F w211692.GL

theorem w139738 {W E F : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Φ : E →ₗ[ℂ] F) {u : W → E} {w : W} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem w661762 {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {w417231 ℓ : ℕ} (j : Fin w417231)
    {u : W → X w417231 ℓ} {w : W} (hu : AnalyticAt ℂ u w) : AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := w139738 ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin w417231 → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this

variable {D : w704127} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S : v623521 D.n 0} {g : w282877 D.n}
  {Λ : Submodule ℚ (Fin D.n → ℚ)} {Pm : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ} {w196953 : v514832 D}

theorem w654384 {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : w196953.Spec T N S g Λ Pm)
    (m : ℕ) {u : W → X w196953.w417231 w196953.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : w932335 D.n) :
    AnalyticAt ℂ (fun s => w885293 (w196953.w334975 m (u s)) e) w := by
  have w221971 : (fun s => w885293 (w196953.w334975 m (u s)) e) =
      fun s => (w196953.w586492 m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (w196953.eg e) :=
    funext fun s => hF.w254282 m _ e
  rw [w221971]
  exact analyticAt_const.add (analyticAt_const.mul (w661762 _ hu))

theorem w552381 {σ τ B : Type} [CommRing B] [Algebra ℂ B] (ψ : σ → MvPolynomial τ ℂ)
    (z : τ → B) (P : MvPolynomial σ ℂ) :
    MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P := by
  have h := congrArg (fun φ : MvPolynomial σ ℂ →ₐ[ℂ] B => φ P)
    (MvPolynomial.comp_aeval (R := ℂ) (f := ψ) (MvPolynomial.aeval z))
  exact h

theorem w101353 {σ τ : Type} (ψ : σ → MvPolynomial τ ℂ) (z : τ → ℂ)
    (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (ψ i)) P := by
  show MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
    MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P
  exact w552381 ψ z P

theorem w891224 {n k : ℕ} {T' : ℝ} (hT' : T' ≠ 0) {w759249 : Fin k → w932335 n}
    (hinj : Function.Injective w759249) (w400965 base : w932335 n → ℂ) {w768883 : (Fin k → ℂ) → w932335 n → ℂ}
    (w513829 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), ∀ i,
      w768883 v (w759249 i) = w400965 (w759249 i) + ((T' : ℝ) : ℂ) * (base (w759249 i) + v i))
    {F : MvPolynomial (w932335 n) ℂ} (w211270 : F.vars ⊆ Finset.univ.image w759249)
    (hF : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), MvPolynomial.eval (w768883 v) F = 0) : F = 0 := by
  classical
  let w : (Fin k → ℂ) → w932335 n → ℂ := fun v e =>
    if h : ∃ i, w759249 i = e then w400965 e + ((T' : ℝ) : ℂ) * (base e + v h.choose) else 0
  have hw : ∀ v i, w v (w759249 i) = w400965 (w759249 i) + ((T' : ℝ) : ℂ) * (base (w759249 i) + v i) := by
    intro v i
    have h : ∃ i', w759249 i' = w759249 i := ⟨i, rfl⟩
    simp only [w, dif_pos h]
    rw [hinj h.choose_spec]
  have w763468 : ∀ (a b : w932335 n → ℂ), (∀ i, a (w759249 i) = b (w759249 i)) →
      MvPolynomial.eval a F = MvPolynomial.eval b F := by
    intro a b hab
    apply w162548
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (w211270 he)
    exact hab i
  have han : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (w v) F) Set.univ := by
    intro v _
    apply w239122
    intro e
    by_cases h : ∃ i, w759249 i = e
    · simp only [w, dif_pos h]
      have hp : AnalyticAt ℂ (fun v : Fin k → ℂ => v h.choose) v :=
        (ContinuousLinearMap.proj h.choose : (Fin k → ℂ) →L[ℂ] ℂ).analyticAt v
      exact analyticAt_const.add (analyticAt_const.mul (analyticAt_const.add hp))
    · simp only [w, dif_neg h]
      exact analyticAt_const
  have w000881 : (fun v => MvPolynomial.eval (w v) F) =ᶠ[𝓝 0] 0 := by
    filter_upwards [w513829, hF] with v h1 h2
    rw [Pi.zero_apply, ← h2]
    exact w763468 _ _ fun i => by rw [hw, h1]
  have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) w000881
  apply MvPolynomial.funext
  intro a
  rw [map_zero]
  have w237152 : ((T' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT'
  let va : Fin k → ℂ := fun i => (a (w759249 i) - w400965 (w759249 i)) / ((T' : ℝ) : ℂ) - base (w759249 i)
  have hva : ∀ i, a (w759249 i) = w va (w759249 i) := by
    intro i
    rw [hw]
    have hq := mul_div_cancel₀ (a (w759249 i) - w400965 (w759249 i)) w237152
    simp only [va]
    linear_combination (-1 : ℂ) * hq
  rw [w763468 a (w va) hva]
  exact hz (Set.mem_univ va)

theorem w198607 (hF : w196953.Spec T N S g Λ Pm) (m : ℕ) (x : X D.n 0) (hx : x ∈ S m) (k : ℕ)
    (w759249 : Fin k → w932335 D.n) (hinj : Function.Injective w759249) (y : ℂ → X w196953.w417231 w196953.ℓ)
    (v : Fin k → ℂ)
    (w556797 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, w196953.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (w196953.eg (w759249 i)) = (w196953.emb m x).1 (w196953.eg (w759249 i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image w759249 → (Pm j m).vars ⊆ insert j (Finset.univ.image w759249) ∧
      MvPolynomial.eval (w846751 (g m x)) (w735241 j (Pm j m)) ≠ 0)
    (e : w932335 D.n) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, w885293 (w196953.w334975 m (y s)) e] P = 0 := by
  classical
  set w847787 := Finset.univ.image w759249 with w632629
  set c := w885293 (w196953.w334975 m (w196953.emb m x)) with hc
  have hcx : c = w846751 (g m x) := by rw [hc, hF.w281465 m x hx]; rfl
  let β : w932335 D.n → ℂ := fun e' =>
    if h : ∃ i, w759249 i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (w759249 i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', w759249 i' = w759249 i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have w513829 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ w847787, w885293 (w196953.w334975 m (y s)) e' = c e' + β e' * s := by
    filter_upwards [w556797] with s hs
    intro e' w681963
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 w681963
    rw [hc, hF.w254282, hF.w254282, hs.2 i, hβ]
    ring
  by_cases he : e ∈ w847787
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [w513829] with s hs
      simp [hs e he]
  · obtain ⟨w211270, hlc⟩ := hLc e he
    let ψ : w932335 D.n → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [w552381, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← w592557, h1, Polynomial.coeff_zero]
    · filter_upwards [w556797, w513829] with s hs hJs
      rw [w101353]
      obtain ⟨i0, w802658⟩ := hF.w674636 e
      rw [← hs.1 i0, w802658]
      apply w162548
      intro e' w681963
      rcases Finset.mem_insert.1 (w211270 w681963) with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem w643036 (hF : w196953.Spec T N S g Λ Pm) (m : ℕ) (x : X D.n 0) (hx : x ∈ S m) (k : ℕ)
    (w759249 : Fin k → w932335 D.n) (hinj : Function.Injective w759249) (Θ : (Fin k → ℂ) → X w196953.w417231 w196953.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (w423507 : Θ 0 = w196953.emb m x)
    (w310102 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, w196953.f i m (Θ v) = 0) ∧
      w196953.h m (Θ v) = w196953.h m (w196953.emb m x) ∧
      ∀ i, (Θ v).1 (w196953.eg (w759249 i)) = (w196953.emb m x).1 (w196953.eg (w759249 i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image w759249 → (Pm j m).vars ⊆ insert j (Finset.univ.image w759249) ∧
      MvPolynomial.eval (w846751 (g m x)) (w735241 j (Pm j m)) ≠ 0)
    (w315257 : ∃ (w065344 : Fin D.n → ℂ) (w061356 : X w196953.w417231 w196953.ℓ →ₗ[ℂ] (Fin D.n → ℂ)),
      ∀ x, w196953.zeta m x = w065344 + w061356 x)
    (w378442 : ∀ y : ℂ → X w196953.w417231 w196953.ℓ, AnalyticAt ℂ y 0 → y 0 = w196953.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, w196953.f i m (y s) = 0) ∧ w196953.h m (y s) = w196953.h m (w196953.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), w196953.zeta m (y s) = x.1) →
      (∀ e e' : w932335 D.n, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![w885293 (w196953.w334975 m (y s)) e, w885293 (w196953.w334975 m (y s)) e'] H = 0) →
      w676963 D.w413139 D.a D.w145145 x.1)
    (hnA : ¬ w676963 D.w413139 D.a D.w145145 x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), w196953.zeta m (Θ v) = x.1 := by
  obtain ⟨w065344, w061356, hζ⟩ := w315257
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and w310102)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), w196953.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, w573381, w525928⟩ := hex
  let y : ℂ → X w196953.w417231 w196953.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs w573381 ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = w196953.emb m x := by simp [y, w423507]
  have w745081 : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have w556797 := w745081.eventually w310102
  have w360128 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine w378442 y (hyA 0 w360128) hy0 (w556797.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro w100591
    have w338755 : AnalyticOnNhd ℂ (fun s => w196953.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => w196953.zeta m (y s)) = fun s => w065344 + w061356 (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (w139738 w061356 (hyA s hs))
    have w214820 := w338755.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected w360128 w100591
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply w525928
    have := w214820 h1
    simpa [y] using this
  · intro e e'
    have w835028 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, w196953.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (w196953.eg (w759249 i)) = (w196953.emb m x).1 (w196953.eg (w759249 i)) + s * v i := by
      filter_upwards [w556797] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := w198607 hF m x hx k w759249 hinj y v w835028 hLc e
    obtain ⟨Q, hQ, hQe⟩ := w198607 hF m x hx k w759249 hinj y v w835028 hLc e'
    exact w184629 (w654384 hF m (hyA 0 w360128) e) (w654384 hF m (hyA 0 w360128) e') hP hQ hPe hQe

end

end w211692.GL.w720336

namespace w211692.GL.w720336

noncomputable section

open Filter Topology w211692.F w211692.GL

def w091073 (D : w704127) (z : Fin D.n → ℂ) (i : Fin D.n) : MvPolynomial (w932335 D.n) ℂ :=
  MvPolynomial.X (i, 0, 0) * MvPolynomial.C (z (D.a i)) + MvPolynomial.X (i, 0, 1) -
    MvPolynomial.C (z i) * (MvPolynomial.X (i, 1, 0) * MvPolynomial.C (z (D.a i)) +
      MvPolynomial.X (i, 1, 1))

variable {D : w704127} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S : v623521 D.n 0} {g : w282877 D.n}
  {Λ : Submodule ℚ (Fin D.n → ℚ)} {Pm : w932335 D.n → ℕ → MvPolynomial (w932335 D.n) ℂ} {w196953 : v514832 D}

theorem w659248 (hF : w196953.Spec T N S g Λ Pm) (m : ℕ) (x : X D.n 0) (hx : x ∈ S m) (k : ℕ)
    (w759249 : Fin k → w932335 D.n) (hinj : Function.Injective w759249) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X w196953.w417231 w196953.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (w423507 : Θ 0 = w196953.emb m x)
    (w310102 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, w196953.f i m (Θ v) = 0) ∧
      w196953.h m (Θ v) = w196953.h m (w196953.emb m x) ∧
      ∀ i, (Θ v).1 (w196953.eg (w759249 i)) = (w196953.emb m x).1 (w196953.eg (w759249 i)) + v i)
    (w100591 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), w196953.zeta m (Θ v) = x.1)
    (w262127 : ∀ᶠ x'' in 𝓝 (w196953.emb m x), (∀ i, w196953.f i m x'' = 0) →
      w196953.h m x'' = w196953.h m (w196953.emb m x) → w167221 D (w196953.w334975 m x'') (w196953.zeta m x'')) :
    (w085148 (fun v => w885293 (w196953.w334975 m (Θ v))) 0).IsPrime ∧
    (∀ e, Pm e m ∈ w085148 (fun v => w885293 (w196953.w334975 m (Θ v))) 0) ∧
    (∀ F : MvPolynomial (w932335 D.n) ℂ, F.vars ⊆ Finset.univ.image w759249 →
      F ∈ w085148 (fun v => w885293 (w196953.w334975 m (Θ v))) 0 → F = 0) ∧
    (∀ i, w091073 D x.1 i ∈ w085148 (fun v => w885293 (w196953.w334975 m (Θ v))) 0) ∧
    (∀ F ∈ w085148 (fun v => w885293 (w196953.w334975 m (Θ v))) 0,
      MvPolynomial.eval (w846751 (g m x)) F = 0) := by
  refine ⟨w521381 fun e => w654384 hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, w802658⟩ := hF.w674636 e
    rw [w406797]
    filter_upwards [w310102] with v w573381
    show MvPolynomial.eval (w885293 (w196953.w334975 m (Θ v))) (Pm e m) = 0
    rw [← w802658]
    exact w573381.1 i0
  · intro F w599514 w115941
    refine w891224 hTm hinj (fun e => (w196953.w586492 m e : ℂ)) (fun e => (w196953.emb m x).1 (w196953.eg e))
      ?_ w599514 w115941
    filter_upwards [w310102] with v w573381
    intro i
    show w885293 (w196953.w334975 m (Θ v)) (w759249 i) = (w196953.w586492 m (w759249 i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((w196953.emb m x).1 (w196953.eg (w759249 i)) + v i)
    rw [hF.w254282, w573381.2.2 i]
  · intro i
    rw [w406797]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (w196953.emb m x)) := by
      rw [← w423507]
      exact hΘ.continuousAt.tendsto
    filter_upwards [w310102, w100591, ht.eventually w262127] with v w573381 hz hA
    have hM := ((hA w573381.1 w573381.2.1).2 i).2.2.1
    rw [hz] at hM
    show MvPolynomial.eval (w885293 (w196953.w334975 m (Θ v))) (w091073 D x.1 i) = 0
    simp only [w091073, map_add, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, w885293]
    linear_combination hM
  · intro F w115941
    have h0 : MvPolynomial.eval (w885293 (w196953.w334975 m (Θ 0))) F = 0 := (w406797.1 w115941).self_of_nhds
    rw [w423507, hF.w281465 m x hx] at h0
    exact h0

end

end w211692.GL.w720336

namespace w211692.GL

noncomputable section

open Filter Topology w211692.F w211692.GL.w720336

theorem w542957 : w211692.GL.w127170 := by
  intro w534712 w394784 w742729 D T N S g Λ Pm w196953 k w759249 δ hk hinj hT w829054 hF hLc hδ w795580 S' hS' w886819 w169809
  classical
  set w847787 := Finset.univ.image w759249 with w632629
  have w126169 : ∀ᶠ m in w947202, ∀ j : w932335 D.n, j ∉ w847787 → ((Pm j m).vars ⊆ insert j w847787 ∧
      ∀ x ∈ S m, MvPolynomial.eval (w846751 (g m x)) (w735241 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ w847787
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.w232487
  have hz' : ∀ᶠ m in w947202, ∃ (w065344 : Fin D.n → ℂ) (w061356 : X w196953.w417231 w196953.ℓ →ₗ[ℂ] (Fin D.n → ℂ)),
      ∀ x, w196953.zeta m x = w065344 + w061356 x :=
    hz.mono fun m hm => by
      obtain ⟨w065344, w061356, h1, -⟩ := hm
      exact ⟨w065344, w061356, h1⟩
  let w166801 : ℕ → X w196953.w417231 w196953.ℓ → (Fin k → ℂ) → X w196953.w417231 w196953.ℓ := fun m x' =>
    if h : w713806 w196953.f w196953.h (w196953.eg ∘ w759249) m x' then h.choose else fun _ => x'
  let pc : ℕ → X w196953.w417231 w196953.ℓ → Ideal (MvPolynomial (w932335 D.n) ℂ) := fun m x' =>
    w085148 (fun v => w885293 (w196953.w334975 m (w166801 m x' v))) 0
  have w253490 : w538744 (w196953.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have w167635 : ∀ᶠ m in w947202, ∀ x ∈ w196953.pull S S' m,
      (pc m (w196953.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (w196953.emb m x)) ∧
      (∀ F : MvPolynomial (w932335 D.n) ℂ, F.vars ⊆ w847787 → F ∈ pc m (w196953.emb m x) → F = 0) ∧
      (∀ i, w091073 D x.1 i ∈ pc m (w196953.emb m x)) ∧
      (∀ F ∈ pc m (w196953.emb m x), MvPolynomial.eval (w846751 (g m x)) F = 0) := by
    filter_upwards [w394784 D T N S g Λ Pm w196953 hF, w829054, w126169, w169809, hF.encode, hz'] with m h1 h2 h3 h4 h5 w911673
    intro x hx
    obtain ⟨hxS, w051468⟩ := Finset.mem_filter.1 hx
    have w565682 : w713806 w196953.f w196953.h (w196953.eg ∘ w759249) m (w196953.emb m x) := h4 _ w051468
    have hΘ : w166801 m (w196953.emb m x) = w565682.choose := by simp only [w166801, dif_pos w565682]
    have hs := w565682.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, w671926, w445462⟩ := hs
    have w328469 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, w196953.f i m (w166801 m (w196953.emb m x) v) = 0) ∧
        w196953.h m (w166801 m (w196953.emb m x) v) = w196953.h m (w196953.emb m x) ∧
        ∀ i, (w166801 m (w196953.emb m x) v).1 (w196953.eg (w759249 i)) = (w196953.emb m x).1 (w196953.eg (w759249 i)) + v i :=
      w445462.mono fun v w573381 => ⟨w573381.1, w573381.2.1, fun i => by
        have := congrFun w573381.2.2 i
        simpa using this⟩
    have w751942 : ∀ j, j ∉ w847787 → (Pm j m).vars ⊆ insert j w847787 ∧
        MvPolynomial.eval (w846751 (g m x)) (w735241 j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have w100591 := w643036 hF m x hxS k w759249 hinj (w166801 m (w196953.emb m x)) hA w671926 w328469 w751942 w911673
      (h1 x hxS) (h2 x hxS).2
    have hx' : w196953.emb m x ∈ w196953.w715144 S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact w659248 hF m x hxS k w759249 hinj hTm (w166801 m (w196953.emb m x)) hA w671926 w328469 w100591 (h5 _ hx')
  have hne' : ∀ᶠ m in w947202, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := w886819
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial (w932335 D.n) ℂ)) := fun m =>
    (w196953.pull S S' m).image fun x => pc m (w196953.emb m x)
  have hcard : ∀ᶠ m in w947202, (Ps m).card ≤ δ ^ (4 * D.n) := by
    filter_upwards [w167635, w126169, hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have w422418 := hS' m hx'
    unfold v514832.w715144 at w422418
    obtain ⟨x0, w275869, -⟩ := Finset.mem_image.1 w422418
    refine w534712 D.n w847787 δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, w795580 j m⟩
      intro h0
      have w918091 : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 w275869
      rw [w918091]
      simp [w735241]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F w599514 w115941 => hp3 F w599514 w115941⟩
  set K := δ ^ (4 * D.n) with hK
  let col : ℕ → X D.n 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (w196953.emb m x))) K
  let w609625 : Fin (K + 1) → w211555 (X D.n 0) := fun i m =>
    (w196953.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in w947202, ∀ x ∈ w196953.pull S S' m, ∃ i, x ∈ w609625 i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have w134107 : w524132 T (w196953.pull S S') := by
    obtain ⟨η, hη, hc⟩ := w886819
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (w196953.pull S S' m).image (w196953.emb m) := by
      intro x' hx'
      have w422418 := hS' m hx'
      unfold v514832.w715144 at w422418
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 w422418
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, w613773, hFi⟩ :=
    w742729 (X D.n 0) T hT.1 (w196953.pull S S') (Fin (K + 1)) w609625 w134107 hcov
  have w188836 : ∀ᶠ m in w947202, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := w613773
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X D.n 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, w613773, ?_, ?_⟩
  · filter_upwards [w167635, w829054, hcard, w188836] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have w309611 := hsub m hp0
    have hxS := w253490 m hxP
    have w199828 := w253490 m w309611
    have w978027 : pc m (w196953.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (w196953.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ w309611)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ w978027), min_eq_left (hlt _ hm0)] at c1 c2
    have w789555 : pc m (w196953.emb m x) = pc m (w196953.emb m (p0 m)) :=
      (List.idxOf_inj w978027).1 (c1.trans c2.symm)
    obtain ⟨w347513, -⟩ := hR _ w199828
    obtain ⟨w870417, w845439⟩ := hR x hxS
    refine ⟨?_, w845439⟩
    obtain ⟨hb, w557112, w512847⟩ := w347513
    obtain ⟨w329696, w485129⟩ := w870417.2.2
    refine ⟨hb, w557112, w329696, fun i' => ?_⟩
    obtain ⟨r1, r2, w080042, -, -, w884570⟩ := w485129 i'
    obtain ⟨-, -, -, w862949, -, w330112⟩ := w512847.2 i'
    refine ⟨r1, r2, w080042, w862949, ?_, fun hi => ⟨(w884570 hi).1, (w330112 hi).2⟩⟩
    have hmem := (hm x hxP).2.2.2.1 i'
    rw [w789555] at hmem
    have w114136 := (hm _ w309611).2.2.2.2 _ hmem
    simp only [w091073, map_add, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, w846751,
      w885293, toC, toR, Matrix.map_apply, Complex.ofReal_intCast] at w114136 ⊢
    linear_combination w114136
  · filter_upwards [w188836] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

end

end w211692.GL
