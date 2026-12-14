import Mathlib
import P.M36557

set_option autoImplicit false

namespace w581521.w632733

theorem w161992 (η : ℝ) (hη : 0 ≤ η) : ∀ (m : Multiset ℝ), (∀ x ∈ m, η ≤ x) →
    η ^ Multiset.card m ≤ m.prod := by
  intro m
  induction m using Multiset.induction_on with
  | empty => intro _; simp
  | cons x m ih =>
    intro h
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ, mul_comm]
    have hx : η ≤ x := h x (Multiset.mem_cons_self x m)
    exact mul_le_mul hx (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))
      (pow_nonneg hη _) (le_trans hη hx)

theorem w296186 (p : Polynomial ℂ) (hp : p.Monic) (τ₀ : ℂ) (η : ℝ) (hη : 0 < η)
    (w740289 : ‖p.eval τ₀‖ < η ^ p.natDegree) : ∃ r, p.IsRoot r ∧ ‖r - τ₀‖ < η := by
  by_contra hcon
  push_neg at hcon
  have hsplit : (p.roots.map fun a => Polynomial.X - Polynomial.C a).prod = p :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp IsAlgClosed.card_roots_eq_natDegree
  have heval : p.eval τ₀ = (p.roots.map fun a => τ₀ - a).prod := by
    conv_lhs => rw [← hsplit]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  have hnorm : ‖p.eval τ₀‖ = ((p.roots.map fun a => τ₀ - a).map fun x => ‖x‖).prod := by
    rw [heval]
    have := map_multiset_prod (normHom : ℂ →*₀ ℝ) (p.roots.map fun a => τ₀ - a)
    simpa using this
  have w800715 := w161992 η hη.le ((p.roots.map fun a => τ₀ - a).map fun x => ‖x‖) (by
    intro x hx
    simp only [Multiset.map_map, Multiset.mem_map, Function.comp] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have hr : p.IsRoot a := (Polynomial.mem_roots hp.ne_zero).1 ha
    rw [norm_sub_rev]
    exact hcon a hr)
  rw [Multiset.card_map, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, ← hnorm] at w800715
  linarith

theorem w518225 (p : Polynomial ℂ) (hp : p.Monic) (r : ℂ) (hr : p.IsRoot r) :
    ‖r‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  have h1 := Polynomial.IsRoot.norm_lt_cauchyBound hp.ne_zero hr
  have h2 : Polynomial.cauchyBound p ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ := by
    unfold Polynomial.cauchyBound
    rw [hp.leadingCoeff, nnnorm_one, div_one, add_comm]
    gcongr
    exact Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊)
      (fun _ _ => by positivity) hi
  have h3 : ((Polynomial.cauchyBound p : NNReal) : ℝ) ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
    have := NNReal.coe_le_coe.2 h2
    simpa using this
  exact le_trans h1.le h3

theorem w519845 {σ : Type} [Fintype σ] (a : MvPolynomial σ ℂ) (ha : a ≠ 0) (y₀ : σ → ℂ)
    (r : ℝ) (hr : 0 < r) : ∃ y, dist y y₀ < r ∧ MvPolynomial.eval y a ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply ha
  refine MvPolynomial.funext_set (fun i => Metric.ball (y₀ i) r)
    (fun i => infinite_of_mem_nhds (y₀ i) (Metric.ball_mem_nhds _ hr)) ?_
  intro x hx
  rw [map_zero]
  apply hcon
  rw [dist_pi_lt_iff hr]
  intro i; exact hx i (Set.mem_univ i)

set_option synthInstance.maxHeartbeats 400000 in
theorem w989661 (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (hP : P.IsPrime)
    (h : MvPolynomial κ ℂ) (hh : h ∉ P) :
    MvPolynomial.zeroLocus ℂ P ⊆
      closure {x ∈ MvPolynomial.zeroLocus ℂ P | MvPolynomial.eval x h ≠ 0} := by
  classical
  haveI : P.IsPrime := hP
  haveI : Algebra.FiniteType ℂ (MvPolynomial κ ℂ ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P)
      (Ideal.Quotient.mkₐ_surjective ℂ P)
  obtain ⟨s, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg ℂ (MvPolynomial κ ℂ ⧸ P)
  set V := MvPolynomial.zeroLocus ℂ P with w885043
  letI : Algebra (MvPolynomial (Fin s) ℂ) (MvPolynomial κ ℂ ⧸ P) := g.toRingHom.toAlgebra
  have hint : ∀ u : MvPolynomial κ ℂ ⧸ P, IsIntegral (MvPolynomial (Fin s) ℂ) u := fun u => hgint u
  haveI : Module.IsTorsionFree (MvPolynomial (Fin s) ℂ) (MvPolynomial κ ℂ ⧸ P) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hginj
  choose L hL using fun i : Fin s => Ideal.Quotient.mk_surjective (g (MvPolynomial.X i))
  set π : (κ → ℂ) → (Fin s → ℂ) := fun z i => MvPolynomial.eval z (L i) with w340954
  have w684597 : Continuous π := continuous_pi fun i => MvPolynomial.continuous_eval (L i)
  let ev : ∀ z, z ∈ V → ((MvPolynomial κ ℂ ⧸ P) →ₐ[ℂ] ℂ) := fun z hz =>
    Ideal.Quotient.liftₐ P (MvPolynomial.aeval z) (fun f hf => hz f hf)
  have w881667 : ∀ z (hz : z ∈ V) f, ev z hz (Ideal.Quotient.mk P f) = MvPolynomial.eval z f := by
    intro z hz f
    simp [ev, Ideal.Quotient.liftₐ_apply, MvPolynomial.coe_aeval_eq_eval]
  have w085300 : ∀ z (hz : z ∈ V) b, ev z hz (g b) = MvPolynomial.eval (π z) b := by
    intro z hz b
    have h1 : (ev z hz).comp g = MvPolynomial.aeval (π z) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, ← hL i, w881667, MvPolynomial.aeval_X]
    have h2 := congrArg (fun φ : MvPolynomial (Fin s) ℂ →ₐ[ℂ] ℂ => φ b) h1
    simpa [MvPolynomial.coe_aeval_eq_eval] using h2
  have w802081 : ∀ z (hz : z ∈ V) (G : Polynomial (MvPolynomial (Fin s) ℂ))
      (u : MvPolynomial κ ℂ ⧸ P),
      ev z hz (Polynomial.aeval u G) = (G.map (MvPolynomial.eval (π z))).eval (ev z hz u) := by
    intro z hz G u
    rw [Polynomial.aeval_def, Polynomial.eval_map]
    have h1 := Polynomial.hom_eval₂ G (algebraMap (MvPolynomial (Fin s) ℂ) (MvPolynomial κ ℂ ⧸ P))
      ((ev z hz : (MvPolynomial κ ℂ ⧸ P) →ₐ[ℂ] ℂ) : (MvPolynomial κ ℂ ⧸ P) →+* ℂ) u
    have h2 : ((ev z hz : (MvPolynomial κ ℂ ⧸ P) →ₐ[ℂ] ℂ) : (MvPolynomial κ ℂ ⧸ P) →+* ℂ).comp
        (algebraMap (MvPolynomial (Fin s) ℂ) (MvPolynomial κ ℂ ⧸ P)) = MvPolynomial.eval (π z) :=
      RingHom.ext fun b => w085300 z hz b
    rw [h2] at h1
    exact h1
  have w640775 : (Ideal.Quotient.mk P h) ≠ 0 := fun h0 => hh (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  obtain ⟨Qh, w390920⟩ : ∃ Q, Q = minpoly (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P h) := ⟨_, rfl⟩
  have w936169 : Qh.Monic := w390920 ▸ minpoly.monic (hint _)
  have w212804 : Polynomial.aeval (Ideal.Quotient.mk P h) Qh = 0 := w390920 ▸ minpoly.aeval _ _
  have ha : Qh.coeff 0 ≠ 0 := by
    intro hc
    obtain ⟨Q', hQ'⟩ := Polynomial.X_dvd_iff.2 hc
    have w369679 : Q'.Monic := by
      have h1 := w936169
      rw [hQ'] at h1
      exact Polynomial.Monic.of_mul_monic_left Polynomial.monic_X h1
    have w970897 : Polynomial.aeval (Ideal.Quotient.mk P h) Q' = 0 := by
      have h1 := w212804
      rw [hQ', map_mul, Polynomial.aeval_X] at h1
      exact (mul_eq_zero.1 h1).resolve_left w640775
    have w795580 : Qh.degree ≤ Q'.degree := w390920 ▸ minpoly.min _ _ w369679 w970897
    rw [hQ', Polynomial.degree_mul, Polynomial.degree_X,
      Polynomial.degree_eq_natDegree w369679.ne_zero] at w795580
    norm_cast at w795580
    omega
  have w827268 : ∀ z (hz : z ∈ V), MvPolynomial.eval (π z) (Qh.coeff 0) ≠ 0 →
      MvPolynomial.eval z h ≠ 0 := by
    intro z hz w713276 h0
    apply w713276
    have h1 := w802081 z hz Qh (Ideal.Quotient.mk P h)
    rw [w212804, map_zero, w881667, h0, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h1
    exact h1.symm
  have w871645 : ∀ j : κ, ∀ z (hz : z ∈ V),
      ((minpoly (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P (MvPolynomial.X j))).map
        (MvPolynomial.eval (π z))).IsRoot (z j) := by
    intro j z hz
    have h1 := w802081 z hz (minpoly (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P (MvPolynomial.X j)))
      (Ideal.Quotient.mk P (MvPolynomial.X j))
    rw [minpoly.aeval, map_zero, w881667, MvPolynomial.eval_X] at h1
    exact h1.symm
  have w708848 : IsClosed V := by
    have h1 : V = ⋂ p ∈ P, {x : κ → ℂ | MvPolynomial.eval x p = 0} := by
      ext x; simp [w885043, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.coe_aeval_eq_eval]
    rw [h1]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have w252588 : {z | z ∈ V ∧ π z = π x}.Finite := by
    refine Set.Finite.subset (Set.Finite.pi (t := fun j => {r | ((minpoly (MvPolynomial (Fin s) ℂ)
      (Ideal.Quotient.mk P (MvPolynomial.X j))).map (MvPolynomial.eval (π x))).IsRoot r})
      fun j => Polynomial.finite_setOf_isRoot ((minpoly.monic (hint _)).map _).ne_zero) ?_
    rintro z ⟨hz, w612976⟩ j _
    have h1 := w871645 j z hz
    rw [w612976] at h1
    exact h1
  have w610183 : ∀ p : κ → ℂ, p ≠ x → ∃ j, p j ≠ x j := fun p hp => Function.ne_iff.1 hp
  choose w403562 hjj' using w610183
  obtain ⟨f, w388461⟩ : ∃ f : MvPolynomial κ ℂ, f = ∏ p ∈ w252588.toFinset, (if hp : p = x then 1 else
      (MvPolynomial.X (w403562 p hp) - MvPolynomial.C (p (w403562 p hp)))) := ⟨_, rfl⟩
  have w948791 : ∀ z, MvPolynomial.eval z f = ∏ p ∈ w252588.toFinset, (if hp : p = x then 1 else
      (z (w403562 p hp) - p (w403562 p hp))) := by
    intro z
    rw [w388461, map_prod]
    apply Finset.prod_congr rfl
    intro p _
    split_ifs <;> simp
  have hfx : MvPolynomial.eval x f ≠ 0 := by
    rw [w948791, Finset.prod_ne_zero_iff]
    intro p _
    split_ifs with hp
    · exact one_ne_zero
    · exact sub_ne_zero.2 (hjj' p hp).symm
  have hsep : ∀ z ∈ V, π z = π x → MvPolynomial.eval z f = MvPolynomial.eval x f → z = x := by
    intro z hz w612976 hzf
    by_contra hzx
    apply hfx
    rw [← hzf, w948791]
    apply Finset.prod_eq_zero (i := z) ((Set.Finite.mem_toFinset w252588).2 ⟨hz, w612976⟩)
    rw [dif_neg hzx, sub_self]
  obtain ⟨F, w517647⟩ : ∃ F, F = minpoly (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P f) := ⟨_, rfl⟩
  have w115941 : F.Monic := w517647 ▸ minpoly.monic (hint _)
  have hFa : Polynomial.aeval (Ideal.Quotient.mk P f) F = 0 := w517647 ▸ minpoly.aeval _ _
  have w548982 : ∀ G, Polynomial.aeval (Ideal.Quotient.mk P f) G = 0 → F ∣ G := fun G hG =>
    w517647 ▸ minpoly.isIntegrallyClosed_dvd (hint _) hG
  have w164261 : ∀ z (hz : z ∈ V),
      (F.map (MvPolynomial.eval (π z))).eval (MvPolynomial.eval z f) = 0 := by
    intro z hz
    have h1 := w802081 z hz F (Ideal.Quotient.mk P f)
    rw [hFa, map_zero, w881667] at h1
    exact h1.symm
  obtain ⟨Φ, w140745, hzb⟩ : ∃ Φ : (Fin s → ℂ) → ℝ, Continuous Φ ∧ ∀ z ∈ V, ∀ j, ‖z j‖ ≤ Φ (π z) := by
    refine ⟨fun y => ∑ j : κ, (1 + ∑ i ∈ Finset.range (minpoly (MvPolynomial (Fin s) ℂ)
      (Ideal.Quotient.mk P (MvPolynomial.X j))).natDegree, ‖MvPolynomial.eval y ((minpoly
      (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P (MvPolynomial.X j))).coeff i)‖),
      continuous_finset_sum _ fun j _ => continuous_const.add
        (continuous_finset_sum _ fun i _ => (MvPolynomial.continuous_eval _).norm), ?_⟩
    intro z hz j
    have hm := (minpoly.monic (hint (Ideal.Quotient.mk P (MvPolynomial.X j)))).map
      (MvPolynomial.eval (π z))
    have h1 := w518225 _ hm (z j) (w871645 j z hz)
    rw [(minpoly.monic (hint _)).natDegree_map] at h1
    simp only [Polynomial.coeff_map] at h1
    refine le_trans h1 ?_
    beta_reduce
    exact Finset.single_le_sum (f := fun j => 1 + ∑ i ∈ Finset.range (minpoly (MvPolynomial (Fin s) ℂ)
      (Ideal.Quotient.mk P (MvPolynomial.X j))).natDegree, ‖MvPolynomial.eval (π z) ((minpoly
      (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P (MvPolynomial.X j))).coeff i)‖)
      (fun j' _ => by positivity) (Finset.mem_univ j)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (π x) 1).exists_bound_of_continuousOn w140745.continuousOn
  have hScl : IsClosed {z | z ∈ V ∧ dist (π z) (π x) ≤ 1 ∧ ε ≤ dist z x} :=
    w708848.inter ((isClosed_le (w684597.dist continuous_const) continuous_const).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const)))
  have w773264 : {z | z ∈ V ∧ dist (π z) (π x) ≤ 1 ∧ ε ≤ dist z x} ⊆ Metric.closedBall 0 (max M 0) := by
    rintro z ⟨hz, w775185, -⟩
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun j => ?_
    exact le_trans (hzb z hz j) (le_trans (Real.le_norm_self _)
      ((hM _ (Metric.mem_closedBall.2 w775185)).trans (le_max_left _ _)))
  have hSc : IsCompact {z | z ∈ V ∧ dist (π z) (π x) ≤ 1 ∧ ε ≤ dist z x} :=
    Metric.isCompact_of_isClosed_isBounded hScl (Metric.isBounded_closedBall.subset w773264)
  have w363611 : Continuous fun z => dist (π z) (π x) + dist (MvPolynomial.eval z f) (MvPolynomial.eval x f) :=
    (w684597.dist continuous_const).add ((MvPolynomial.continuous_eval f).dist continuous_const)
  obtain ⟨δ, hδ, w386953⟩ : ∃ δ > 0, ∀ z ∈ {z | z ∈ V ∧ dist (π z) (π x) ≤ 1 ∧ ε ≤ dist z x},
      δ ≤ dist (π z) (π x) + dist (MvPolynomial.eval z f) (MvPolynomial.eval x f) := by
    rcases Set.eq_empty_or_nonempty {z | z ∈ V ∧ dist (π z) (π x) ≤ 1 ∧ ε ≤ dist z x} with hemp | w713276
    · exact ⟨1, one_pos, fun z hz => by rw [hemp] at hz; simp at hz⟩
    · obtain ⟨z₀, hz₀, w159613⟩ := hSc.exists_isMinOn w713276 w363611.continuousOn
      refine ⟨_, ?_, fun z hz => isMinOn_iff.1 w159613 z hz⟩
      obtain ⟨w664134, -, w407388⟩ := hz₀
      by_contra hle
      push_neg at hle
      have e1 := dist_nonneg (x := π z₀) (y := π x)
      have e2 := dist_nonneg (x := MvPolynomial.eval z₀ f) (y := MvPolynomial.eval x f)
      have h1 : dist (π z₀) (π x) = 0 := le_antisymm (by linarith) e1
      have h2 : dist (MvPolynomial.eval z₀ f) (MvPolynomial.eval x f) = 0 :=
        le_antisymm (by linarith) e2
      have h3 := hsep z₀ w664134 (dist_eq_zero.1 h1) (dist_eq_zero.1 h2)
      rw [h3, dist_self] at w407388
      linarith

  have hF0 : (F.map (MvPolynomial.eval (π x))).eval (MvPolynomial.eval x f) = 0 := w164261 x hx
  have w471009 : Continuous fun y : Fin s → ℂ =>
      (F.map (MvPolynomial.eval y)).eval (MvPolynomial.eval x f) := by
    have h1 : (fun y : Fin s → ℂ => (F.map (MvPolynomial.eval y)).eval (MvPolynomial.eval x f)) =
        fun y => ∑ i ∈ Finset.range (F.natDegree + 1),
          MvPolynomial.eval y (F.coeff i) * (MvPolynomial.eval x f) ^ i := by
      funext y
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    rw [h1]
    exact continuous_finset_sum _ fun i _ => (MvPolynomial.continuous_eval _).mul continuous_const
  have w117014 : 0 < (δ / 2) ^ F.natDegree := pow_pos (half_pos hδ) _
  obtain ⟨ρ, hρ, w464901⟩ := Metric.continuousAt_iff.1 (w471009.continuousAt (x := π x)) _ w117014
  obtain ⟨y, w590547, hya⟩ := w519845 (Qh.coeff 0) ha (π x) (min ρ (min 1 (δ / 2)))
    (lt_min hρ (lt_min one_pos (half_pos hδ)))
  have w751302 : dist y (π x) < ρ := lt_of_lt_of_le w590547 (min_le_left _ _)
  have hy1 : dist y (π x) < 1 := lt_of_lt_of_le w590547 ((min_le_right _ _).trans (min_le_left _ _))
  have w166446 : dist y (π x) < δ / 2 := lt_of_lt_of_le w590547 ((min_le_right _ _).trans (min_le_right _ _))
  have w740289 := w464901 w751302
  rw [hF0, dist_zero_right] at w740289
  obtain ⟨τ, hτ, w661028⟩ := w296186 (F.map (MvPolynomial.eval y)) (w115941.map _)
    (MvPolynomial.eval x f) (δ / 2) (half_pos hδ) (by rwa [w115941.natDegree_map])
  obtain ⟨z, hzV, w612976, hzf⟩ : ∃ z ∈ V, π z = y ∧ MvPolynomial.eval z f = τ := by
    letI : Algebra (Polynomial (MvPolynomial (Fin s) ℂ)) (MvPolynomial κ ℂ ⧸ P) :=
      (Polynomial.aeval (Ideal.Quotient.mk P f)).toRingHom.toAlgebra
    have hA : ∀ G, algebraMap (Polynomial (MvPolynomial (Fin s) ℂ)) (MvPolynomial κ ℂ ⧸ P) G =
        Polynomial.aeval (Ideal.Quotient.mk P f) G := fun G => rfl
    haveI : Algebra.IsIntegral (Polynomial (MvPolynomial (Fin s) ℂ)) (MvPolynomial κ ℂ ⧸ P) :=
      ⟨fun u => by
        obtain ⟨p, w527694, hp⟩ := hint u
        refine ⟨p.map Polynomial.C, w527694.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have h1 : (algebraMap (Polynomial (MvPolynomial (Fin s) ℂ)) (MvPolynomial κ ℂ ⧸ P)).comp
            Polynomial.C = algebraMap (MvPolynomial (Fin s) ℂ) (MvPolynomial κ ℂ ⧸ P) :=
          RingHom.ext fun b => by rw [RingHom.comp_apply, hA, Polynomial.aeval_C]
        rw [h1]; exact hp⟩
    obtain ⟨m, hm⟩ : ∃ m : Ideal (Polynomial (MvPolynomial (Fin s) ℂ)),
        m = RingHom.ker (Polynomial.eval₂RingHom (MvPolynomial.eval y) τ) := ⟨_, rfl⟩
    haveI : m.IsPrime := hm ▸ RingHom.ker_isPrime _
    have hmem : ∀ G : Polynomial (MvPolynomial (Fin s) ℂ),
        G ∈ m ↔ (G.map (MvPolynomial.eval y)).eval τ = 0 := by
      intro G
      rw [hm, RingHom.mem_ker, Polynomial.coe_eval₂RingHom, Polynomial.eval_map]
    have hle : (⊥ : Ideal (MvPolynomial κ ℂ ⧸ P)).under (Polynomial (MvPolynomial (Fin s) ℂ)) ≤ m := by
      intro G hG
      have w736210 : Polynomial.aeval (Ideal.Quotient.mk P f) G = 0 := by
        have h1 : algebraMap (Polynomial (MvPolynomial (Fin s) ℂ)) (MvPolynomial κ ℂ ⧸ P) G ∈
            (⊥ : Ideal (MvPolynomial κ ℂ ⧸ P)) := hG
        rw [Ideal.mem_bot] at h1; exact h1
      obtain ⟨c, hc⟩ := w548982 G w736210
      rw [hc]
      exact Ideal.mul_mem_right _ _ ((hmem _).2 hτ)
    obtain ⟨Q, -, hQp, w544475⟩ := Ideal.exists_ideal_over_prime_of_isIntegral m ⊥ hle
    have hQ' : Q.comap (Ideal.Quotient.mk P) ≠ ⊤ := by
      intro htop
      apply hQp.ne_top
      rw [Ideal.eq_top_iff_one] at htop ⊢
      rw [Ideal.mem_comap, map_one] at htop
      exact htop
    obtain ⟨M, w057181, w187120⟩ := Ideal.exists_le_maximal _ hQ'
    obtain ⟨z, w926280⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton).1 w057181
    have w816750 : ∀ w ∈ Q.comap (Ideal.Quotient.mk P), MvPolynomial.eval z w = 0 := by
      intro w hw
      have h1 := w187120 hw
      rw [w926280, MvPolynomial.mem_vanishingIdeal_singleton_iff] at h1
      simpa [MvPolynomial.coe_aeval_eq_eval] using h1
    have hzV : z ∈ V := by
      intro p hp
      have h1 : p ∈ Q.comap (Ideal.Quotient.mk P) := by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hp]; exact Q.zero_mem
      simpa [MvPolynomial.coe_aeval_eq_eval] using w816750 p h1
    have w409619 : ∀ u ∈ Q, ev z hzV u = 0 := by
      intro u hu
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective u
      rw [w881667]; exact w816750 w (by rw [Ideal.mem_comap]; exact hu)
    have w710219 : ∀ G ∈ m, Polynomial.aeval (Ideal.Quotient.mk P f) G ∈ Q := fun G hG => by
      rw [← w544475] at hG; exact hG
    refine ⟨z, hzV, ?_, ?_⟩
    · funext i
      have hG : (Polynomial.C (MvPolynomial.X i - MvPolynomial.C (y i)) :
          Polynomial (MvPolynomial (Fin s) ℂ)) ∈ m := by
        rw [hmem]; simp
      have h1 := w409619 _ (w710219 _ hG)
      rw [w802081] at h1
      simp only [map_sub, Polynomial.map_sub, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_C,
        MvPolynomial.eval_X, MvPolynomial.eval_C] at h1
      exact sub_eq_zero.1 h1
    · have hG : (Polynomial.X - Polynomial.C (MvPolynomial.C τ) :
          Polynomial (MvPolynomial (Fin s) ℂ)) ∈ m := by
        rw [hmem]; simp
      have h1 := w409619 _ (w710219 _ hG)
      rw [w802081] at h1
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, MvPolynomial.eval_C] at h1
      rw [w881667] at h1
      exact sub_eq_zero.1 h1
  have w055033 : z ∉ {z | z ∈ V ∧ dist (π z) (π x) ≤ 1 ∧ ε ≤ dist z x} := by
    intro w055033
    have h1 := w386953 z w055033
    rw [w612976, hzf] at h1
    have h2 : dist τ (MvPolynomial.eval x f) < δ / 2 := by rw [dist_eq_norm]; exact w661028
    linarith
  have w578117 : dist z x < ε := by
    by_contra hc
    push_neg at hc
    exact w055033 ⟨hzV, by rw [w612976]; exact hy1.le, hc⟩
  exact ⟨z, ⟨hzV, w827268 z hzV (by rw [w612976]; exact hya)⟩, by rw [dist_comm]; exact w578117⟩

theorem w859217 : w050716 := by
  intro κ _ P hP h hh
  exact w989661 κ P hP h hh

end w581521.w632733
