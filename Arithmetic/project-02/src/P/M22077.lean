import P.M11120

namespace w439130.w902588.w647378.w001147

open w439130.w902588

private theorem w669119 {i lt w222901 : Fin 2} (w713276 : lt ≠ w222901) (hi : i ≠ w222901) : i = lt := by
  fin_cases i <;> fin_cases lt <;> fin_cases w222901 <;> simp_all

private theorem w598826 {k A : Type} [Field k] [CommRing A] [Algebra k A] {lt w222901 : Fin 2}
    (w713276 : lt ≠ w222901) (w : Fin 2 → A) (g : MvPolynomial (Fin 2) k) :
    (w443233 w222901 g).eval₂ (Polynomial.aeval (w lt)).toRingHom (w w222901) = MvPolynomial.aeval w g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [w443233, Polynomial.algebraMap_apply]
  | add f g hf hg =>
    simp only [w443233, map_add, Polynomial.eval₂_add] at *
    rw [hf, hg]
  | mul_X f i ih =>
    simp only [w443233, map_mul, Polynomial.eval₂_mul, MvPolynomial.aeval_X] at *
    rw [ih]
    congr 1
    by_cases hi : i = w222901
    · subst hi
      simp
    · have w425870 := w669119 w713276 hi
      subst w425870
      simp [hi]

private theorem w544017 {k : Type} [Field k] (w222901 : Fin 2) (g : MvPolynomial (Fin 2) k) :
    Polynomial.derivative (w443233 w222901 g) = w443233 w222901 (MvPolynomial.pderiv w222901 g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [w443233, Polynomial.algebraMap_apply]
  | add f g hf hg =>
    simp only [w443233, map_add] at *
    rw [hf, hg]
  | mul_X f i ih =>
    simp only [w443233, map_mul, Polynomial.derivative_mul, MvPolynomial.pderiv_mul, map_add,
      MvPolynomial.aeval_X] at *
    rw [ih]
    by_cases hi : i = w222901
    · subst hi
      simp
    · simp [hi, MvPolynomial.pderiv_X]

private theorem w921950 {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K]
    (hL : w325526) (P : w877358 k K) {x : K} (hx : P.v494659 0 x) (q : Polynomial k) :
    P.v494659 0 (Polynomial.aeval x q) ∧ P.val (Polynomial.aeval x q) = q.eval (P.val x) := by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, Polynomial.eval_C]
    exact ⟨P.w133803 hL.w041664 c, P.w154774 hL.w633397 hL.w252861 hL.w041664 hL.w701526 c⟩
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add,
      P.v854966 hL.w633397 hL.w252861 hL.w041664 hL.w701526 hp.1 hq.1, hp.2, hq.2]
    exact ⟨hL.w252861 k K P 0 _ _ hp.1 hq.1, rfl⟩
  | monomial n c ih =>
    have e : Polynomial.C c * Polynomial.X ^ (n + 1) =
        Polynomial.C c * Polynomial.X ^ n * Polynomial.X := by ring
    rw [e, map_mul, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X,
      P.v939105 hL.w633397 hL.w252861 hL.w041664 hL.w701526 ih.1 hx, ih.2]
    exact ⟨by simpa using P.w058150 hL.w633397 ih.1 hx, rfl⟩

theorem w320651 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    (hL : w325526) (lt w222901 : Fin 2) (w713276 : lt ≠ w222901) (v : Fin 2 → F)
    (g : MvPolynomial (Fin 2) k) (hg : MvPolynomial.aeval v g = 0) (w295639 : (w443233 w222901 g).Monic)
    (w795580 : ((w443233 w222901 g).natDegree : ℤ) = (v964276 k (v lt)).w438562)
    (hgen : IntermediateField.adjoin k {v lt, v w222901} = ⊤)
    (hreg : ∀ Q : w877358 k F, Q.v494659 0 (v lt) → Q.v494659 0 (v w222901))
    (hnc : ∀ c : k, v lt ≠ algebraMap k F c) (p : Fin 2 → k) (hp : MvPolynomial.eval p g = 0) :
    (∃ Q : w877358 k F, ∀ i, Q.v494659 1 (v i - algebraMap k F (p i))) ∧
    ∀ Q : w877358 k F, (∀ i, Q.v494659 1 (v i - algebraMap k F (p i))) →
      (∀ Q' : w877358 k F, (∀ i, Q'.v494659 1 (v i - algebraMap k F (p i))) → Q' = Q) →
      MvPolynomial.eval p (MvPolynomial.pderiv w222901 g) = 0 →
      Q.v494659 2 (v lt - algebraMap k F (p lt)) := by
  classical
  have hF0 : IntermediateField.adjoin k {v lt} ≠ ⊥ := by
    intro h
    have hmem : v lt ∈ IntermediateField.adjoin k {v lt} :=
      IntermediateField.mem_adjoin_simple_self k (v lt)
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact hnc c hc.symm
  obtain ⟨w824687, w494229⟩ := hL.w603287 k F _ hF0
  obtain ⟨-, hpd⟩ := hL.w438562 k F (v lt) hnc
  set w042989 : IntermediateField k F := IntermediateField.adjoin k {v lt} with w009718
  have := w824687
  have := w494229
  obtain ⟨t0, w846707⟩ : ∃ t0 : w042989, algebraMap w042989 F t0 = v lt :=
    ⟨_, IntermediateField.AdjoinSimple.algebraMap_gen k (v lt)⟩
  have hn : (w443233 w222901 g).natDegree = Module.finrank w042989 F := by exact_mod_cast w795580.trans hpd
  obtain ⟨H, w736681⟩ : ∃ H : Polynomial w042989, H = (w443233 w222901 g).map (Polynomial.aeval (R := k) t0).toRingHom :=
    ⟨_, rfl⟩
  obtain ⟨h0, w627676⟩ :
      ∃ h0 : Polynomial k, h0 = (w443233 w222901 g).map (Polynomial.aeval (p lt)).toRingHom := ⟨_, rfl⟩
  have w352765 : H.Monic := w736681 ▸ w295639.map _
  have w403624 : H.natDegree = Module.finrank w042989 F := by rw [w736681, w295639.natDegree_map, hn]
  have hcomp : (algebraMap w042989 F).comp (Polynomial.aeval (R := k) t0).toRingHom =
      (Polynomial.aeval (v lt)).toRingHom := by
    refine RingHom.ext fun q => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← w846707]
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k w042989 F) t0 q).symm
  have hHs : Polynomial.aeval (v w222901) H = 0 := by
    rw [w736681, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, w598826 w713276 v g, hg]
  have w372025 : ∀ f : MvPolynomial (Fin 2) k, MvPolynomial.aeval p f = MvPolynomial.eval p f := by
    intro f
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    rfl
  have w494332 : h0.eval (p w222901) = 0 := by
    rw [w627676, Polynomial.eval_map, w598826 w713276 p g, w372025, hp]
  have w703779 : MvPolynomial.eval p (MvPolynomial.pderiv w222901 g) = 0 →
      (Polynomial.derivative h0).eval (p w222901) = 0 := by
    intro hd
    rw [w627676, Polynomial.derivative_map, w544017, Polynomial.eval_map,
      w598826 w713276 p, w372025, hd]
  have hint : IsIntegral w042989 (v w222901) := Algebra.IsIntegral.isIntegral _
  have htop : IntermediateField.adjoin w042989 {v w222901} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k {v lt, v w222901} := by rw [hgen]; trivial
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hx
    exact hx
  have w159613 : (minpoly w042989 (v w222901)).natDegree = Module.finrank w042989 F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have w434261 : H = minpoly w042989 (v w222901) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) w352765
      (minpoly.dvd w042989 _ hHs) (by rw [w403624, w159613])
  have hχs : Polynomial.aeval (v w222901) (LinearMap.mulLeft w042989 (v w222901)).charpoly = 0 := by
    have h1 := LinearMap.aeval_self_charpoly (LinearMap.mulLeft w042989 (v w222901))
    have h2 := Polynomial.aeval_algHom_apply (Algebra.lmul w042989 F) (v w222901)
      (LinearMap.mulLeft w042989 (v w222901)).charpoly
    have h3 := congrArg (fun f : Module.End w042989 F => f 1) (h2.symm.trans h1)
    simpa using h3
  have w299011 : (LinearMap.mulLeft w042989 (v w222901)).charpoly = H := by
    rw [w434261]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (LinearMap.charpoly_monic _) (minpoly.dvd w042989 _ hχs)
      (by rw [LinearMap.charpoly_natDegree, w159613])
  obtain ⟨u0, w083087⟩ : ∃ u0 : w042989, u0 = t0 - algebraMap k w042989 (p lt) := ⟨_, rfl⟩
  have w531330 : algebraMap w042989 F u0 = v lt - algebraMap k F (p lt) := by
    rw [w083087, map_sub, w846707, ← IsScalarTower.algebraMap_apply]
  have hu : v lt - algebraMap k F (p lt) ≠ 0 := by
    intro h
    exact hnc (p lt) (sub_eq_zero.mp h)
  have hu0 : u0 ≠ 0 := by
    intro h
    rw [h, map_zero] at w531330
    exact hu w531330.symm
  have w039585 : t0 ≠ 0 := by
    intro h
    rw [h, map_zero] at w846707
    exact hnc 0 (by rw [map_zero, w846707])
  have w127870 : ∀ Q : w877358 k F, Q.v494659 1 (v lt - algebraMap k F (p lt)) → (Q.v746011 w042989).v494659 1 u0 := by
    intro Q hQ
    have h1 := (Q.w428718 hu).mp hQ
    rw [← w531330, hL.w565501 k w042989 F Q u0 hu0] at h1
    refine Or.inr ?_
    by_contra hlt
    have ho : (Q.v746011 w042989).v121985 u0 ≤ 0 := by omega
    nlinarith [(Nat.cast_nonneg (Q.w444202 w042989) : (0 : ℤ) ≤ _)]
  have w974735 : ∀ Q : w877358 k F, (Q.v746011 w042989).v494659 1 u0 → Q.w444202 w042989 ≠ 0 →
      Q.v494659 1 (v lt - algebraMap k F (p lt)) := by
    intro Q hP hr
    refine Or.inr ?_
    rw [← w531330, hL.w565501 k w042989 F Q u0 hu0]
    have h1 := ((Q.v746011 w042989).w428718 hu0).mp hP
    have h2 : (1 : ℤ) ≤ Q.w444202 w042989 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    nlinarith
  have hP0 : ∀ P0 : w877358 k w042989, P0.v494659 1 u0 → P0.v494659 0 t0 ∧ P0.val t0 = p lt := by
    intro P0 h
    rw [w083087] at h
    refine ⟨?_, P0.v994837 hL.w633397 hL.w252861 hL.w041664 hL.w701526 h⟩
    have e : t0 = (t0 - algebraMap k w042989 (p lt)) + algebraMap k w042989 (p lt) := by ring
    rw [e]
    exact hL.w252861 k w042989 P0 0 _ _ (P0.w826404 (by norm_num) h) (P0.w133803 hL.w041664 _)
  have w109371 : ∀ Q : w877358 k F, (Q.v746011 w042989).v494659 1 u0 → Q.v494659 0 (v w222901) := by
    intro Q hP
    apply hreg
    have h1 := (((Q.v746011 w042989).w428718 w039585).mp (hP0 _ hP).1)
    refine Or.inr ?_
    rw [← w846707, hL.w565501 k w042989 F Q t0 w039585]
    exact mul_nonneg (Nat.cast_nonneg _) h1
  have hLHS : ∀ P0 : w877358 k w042989, P0.v494659 1 u0 →
      ∑ i ∈ Finset.range (H.natDegree + 1),
        Polynomial.C (P0.val (H.coeff i)) * Polynomial.X ^ i = h0 := by
    intro P0 hP
    obtain ⟨w112245, w107972⟩ := hP0 P0 hP
    have hc : ∀ i, P0.val (H.coeff i) = h0.coeff i := by
      intro i
      have h1 := (w921950 hL P0 w112245 ((w443233 w222901 g).coeff i)).2
      rw [w107972] at h1
      rw [w736681, w627676, Polynomial.coeff_map, Polynomial.coeff_map]
      simpa [Polynomial.coe_aeval_eq_eval] using h1
    simp_rw [hc, Polynomial.C_mul_X_pow_eq_monomial]
    refine (Polynomial.as_sum_range' h0 _ ?_).symm
    have : h0.natDegree ≤ H.natDegree := by
      rw [w627676, w736681, w295639.natDegree_map, w295639.natDegree_map]
    omega
  have w358084 : ∀ Q : w877358 k F, Q.v494659 1 (v lt - algebraMap k F (p lt)) →
      Q.v494659 1 (v w222901 - algebraMap k F (p w222901)) → ∀ i, Q.v494659 1 (v i - algebraMap k F (p i)) := by
    intro Q h1 h2 i
    by_cases hi : i = w222901
    · subst hi
      exact h2
    · rw [w669119 w713276 hi]
      exact h1
  have w618006 : ∀ P0 : w877358 k w042989, P0.v494659 1 u0 → ∃ S : Finset (w877358 k F),
      (∀ Q, Q.v746011 w042989 = P0 ↔ Q ∈ S) ∧
      h0 = ∏ Q ∈ S, (Polynomial.X - Polynomial.C (Q.val (v w222901))) ^ Q.w444202 w042989 := by
    intro P0 hP
    obtain ⟨S, hS, -, w728137⟩ := hL.w454560 k w042989 F P0 (v w222901)
      (fun Q hQ => w109371 Q (by rw [hQ]; exact hP))
    rw [w299011, hLHS P0 hP] at w728137
    exact ⟨S, hS, w728137⟩
  refine ⟨?_, ?_⟩
  ·
    have w579418 : ∃ Q : w877358 k F, Q.v494659 1 (v lt - algebraMap k F (p lt)) := by
      by_contra hno
      push Not at hno
      have hle : ∀ Q : w877358 k F, Q.v121985 (v lt - algebraMap k F (p lt)) ≤ 0 := by
        intro Q
        have h := hno Q
        simp only [w877358.v494659, not_or, not_le] at h
        omega
      have w937357 : ∃ Q : w877358 k F, Q.v121985 (v lt - algebraMap k F (p lt)) < 0 := by
        by_contra h
        push Not at h
        obtain ⟨c, hc⟩ := hL.w596665 k F _ (fun Q => Or.inr (h Q))
        exact hnc (c + p lt) (by rw [map_add, ← hc]; ring)
      obtain ⟨w828684, w307765⟩ := w937357
      have w842001 := hL.w962636 k F _ hu
      simp only [v211053.v957260, Finsupp.sum] at w842001
      have hmem : w828684 ∈ (v964276 k (v lt - algebraMap k F (p lt))).support := by
        rw [Finsupp.mem_support_iff, v432712 hL.w907986 hu w828684]
        omega
      rw [← Finset.add_sum_erase _ _ hmem, v432712 hL.w907986 hu w828684] at w842001
      have w220781 : ∑ x ∈ (v964276 k (v lt - algebraMap k F (p lt))).support.erase w828684,
          (v964276 k (v lt - algebraMap k F (p lt))) x ≤ 0 :=
        Finset.sum_nonpos fun Q _ => by rw [v432712 hL.w907986 hu Q]; exact hle Q
      omega
    obtain ⟨w413276, w146387⟩ := w579418
    have hP := w127870 w413276 w146387
    obtain ⟨S, hS, w728137⟩ := w618006 _ hP
    have h := congrArg (Polynomial.eval (p w222901)) w728137
    rw [w494332, Polynomial.eval_prod] at h
    obtain ⟨Q, w403273, hQ⟩ := Finset.prod_eq_zero_iff.mp h.symm
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hQ
    have hr : Q.w444202 w042989 ≠ 0 := by
      intro h'
      rw [h', pow_zero] at hQ
      exact one_ne_zero hQ
    have w573381 : Q.val (v w222901) = p w222901 := (sub_eq_zero.mp ((pow_eq_zero_iff hr).mp hQ)).symm
    have hPQ : (Q.v746011 w042989).v494659 1 u0 := by rw [(hS Q).mpr w403273]; exact hP
    refine ⟨Q, w358084 Q (w974735 Q hPQ hr) ?_⟩
    have h2 := Q.w086193 hL.w701526 (w109371 Q hPQ)
    rwa [w573381] at h2
  ·
    intro Q hQ huniq w197245
    have hP := w127870 Q (hQ lt)
    obtain ⟨S, hS, w728137⟩ := w618006 _ hP
    have w403273 : Q ∈ S := (hS Q).mp rfl
    have w734758 : Q.val (v w222901) = p w222901 :=
      Q.v994837 hL.w633397 hL.w252861 hL.w041664 hL.w701526 (hQ w222901)
    rw [← Finset.mul_prod_erase S _ w403273, w734758] at w728137
    have hR : (∏ Q' ∈ S.erase Q,
        (Polynomial.X - Polynomial.C (Q'.val (v w222901))) ^ Q'.w444202 w042989).eval (p w222901) ≠ 0 := by
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro Q' hQ'
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases hr : Q'.w444202 w042989 = 0
      · rw [hr, pow_zero]
        exact one_ne_zero
      apply pow_ne_zero
      intro w573381
      have hv' : Q'.val (v w222901) = p w222901 := (sub_eq_zero.mp w573381).symm
      obtain ⟨hne', w675936⟩ := Finset.mem_erase.mp hQ'
      have hPQ : (Q'.v746011 w042989).v494659 1 u0 := by rw [(hS Q').mpr w675936]; exact hP
      have h2 := Q'.w086193 hL.w701526 (w109371 Q' hPQ)
      rw [hv'] at h2
      exact hne' (huniq Q' (w358084 Q' (w974735 Q' hPQ hr) h2))
    have w367731 : 2 ≤ Q.w444202 w042989 := by
      by_contra hlt
      have w869464 : Q.w444202 w042989 = 0 ∨ Q.w444202 w042989 = 1 := by omega
      rcases w869464 with h | h
      · rw [h, pow_zero, one_mul] at w728137
        rw [w728137] at w494332
        exact hR w494332
      · have hd := w703779 w197245
        rw [w728137, h, pow_one] at hd
        simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
          add_zero] at hd
        exact hR hd
    refine Or.inr ?_
    rw [← w531330, hL.w565501 k w042989 F Q u0 hu0]
    have h1 := ((Q.v746011 w042989).w428718 hu0).mp hP
    have h2 : (2 : ℤ) ≤ Q.w444202 w042989 := by exact_mod_cast w367731
    nlinarith

end w439130.w902588.w647378.w001147
