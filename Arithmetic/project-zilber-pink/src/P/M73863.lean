import Mathlib
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Complex Filter Topology MeasureTheory

theorem w580603 {ι : Type} [Countable ι] {U : Set ℂ} (ho : IsOpen U) (hc : IsConnected U) {f : ι → ℂ → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) (h : ∀ u ∈ U, ∃ i, f i u = 0) : ∃ i, ∀ u ∈ U, f i u = 0 := by
  by_contra! hn
  have h1 : ∀ i, ∀ᵐ u ∂(volume.restrict U), f i u ≠ 0 := fun i =>
    ((hf i).eqOn_zero_or_eventually_ne_zero_of_preconnected hc.2).elim
      (fun e => by obtain ⟨u, hu, h0⟩ := hn i; exact absurd (e hu) h0)
      fun e => ae_restrict_le_codiscreteWithin ho.measurableSet e
  have : (ae (volume.restrict U)).NeBot := ae_restrict_neBot.2 (ho.measure_pos volume hc.1).ne'
  obtain ⟨u, a, b⟩ := ((ae_all_iff.2 h1).and (ae_restrict_mem ho.measurableSet)).exists
  obtain ⟨i, hi⟩ := h u b
  exact a i hi
theorem w007236 {d : Type} {U : Set ℂ} {w : ℂ → d → ℂ} (hw : ∀ i, AnalyticOnNhd ℂ (fun u => w u i) U)
    (c : MvPolynomial d ℚ) : AnalyticOnNhd ℂ (fun u => MvPolynomial.aeval (w u) c) U := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hw i)
theorem w057004 {d : Type} [Finite d] {U : Set ℂ} (ho : IsOpen U) (hc : IsConnected U) {w : ℂ → d → ℂ}
    (hw : ∀ i, AnalyticOnNhd ℂ (fun u => w u i) U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (h : ∀ u ∈ U, (MvPolynomial.aeval (w u) : MvPolynomial d ℚ →ₐ[ℚ] ℂ).toRingHom.IsIntegralElem (f u)) :
    ∃ P : Polynomial (MvPolynomial d ℚ), P.Monic ∧ ∀ u ∈ U,
      P.eval₂ (MvPolynomial.aeval (w u) : MvPolynomial d ℚ →ₐ[ℚ] ℂ).toRingHom (f u) = 0 := by
  have c1 : Countable (MvPolynomial d ℚ) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (by simp))
  have c2 : Countable (Polynomial (MvPolynomial d ℚ)) := Cardinal.mk_le_aleph0_iff.1
    (Polynomial.cardinalMk_le_max.trans (by simp))
  obtain ⟨P, hP⟩ := w580603 (ι := {P : Polynomial (MvPolynomial d ℚ) // P.Monic}) ho hc
    (f := fun P u => P.1.eval₂ (MvPolynomial.aeval (w u) : MvPolynomial d ℚ →ₐ[ℚ] ℂ).toRingHom (f u))
    (fun P => by
      simp only [Polynomial.eval₂_eq_sum_range]
      exact Finset.analyticOnNhd_fun_sum _ fun k _ => (w007236 hw _).mul (hf.pow k))
    fun u hu => let ⟨P, a, b⟩ := h u hu; ⟨⟨P, a⟩, b⟩
  exact ⟨P.1, P.2, hP⟩
theorem w328507 {σ : Type} (f : MvPolynomial σ ℤ) {D q : ℕ} (hq : 0 < q) (hD : f.totalDegree ≤ D) (a : σ → ℤ) :
    MvPolynomial.aeval (fun i => (a i : ℂ) / q) f * (q : ℂ) ^ D ∈ (Int.castRingHom ℂ).range := by
  have h0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.sum_mul]
  refine sum_mem fun μ hμ => ?_
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ((MvPolynomial.le_totalDegree hμ).trans hD)
  refine ⟨f.coeff μ * (∏ i ∈ μ.support, a i ^ μ i) * q ^ e, ?_⟩
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, pow_add, Finsupp.sum]
  simp; field_simp
theorem w680485 {σ : Type} {p : Polynomial (MvPolynomial σ ℤ)} (hp : p.Monic) {X q : ℕ} (hq : 0 < q)
    (hD : ∀ k, (p.coeff k).totalDegree ≤ (p.natDegree - k) * X) (a : σ → ℤ) {x : ℂ}
    (h : p.eval₂ (MvPolynomial.aeval (fun i => (a i : ℂ) / q) : MvPolynomial σ ℤ →ₐ[ℤ] ℂ).toRingHom x = 0) :
    IsIntegral ℤ ((q : ℂ) ^ X * x) ∧ (minpoly ℚ ((q : ℂ) ^ X * x)).natDegree ≤ p.natDegree := by
  set P := p.map (MvPolynomial.aeval (fun i => (a i : ℂ) / q) : MvPolynomial σ ℤ →ₐ[ℤ] ℂ).toRingHom with hP
  have hm : P.Monic := hp.map _
  have hd : P.natDegree = p.natDegree := hp.natDegree_map _
  obtain ⟨Q, h1, h2, h3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := Int.castRingHom ℂ)
    (p := P.scaleRoots ((q : ℂ) ^ X)) ((Polynomial.lifts_iff_coeff_lifts _).2 fun k => by
      rw [Polynomial.coeff_scaleRoots, hd, ← pow_mul, mul_comm X, hP, Polynomial.coeff_map]
      exact w328507 _ hq (hD k) a) ((Polynomial.monic_scaleRoots_iff _).2 hm)
  have h4 : Q.eval₂ (Int.castRingHom ℂ) ((q : ℂ) ^ X * x) = 0 := by
    rw [← Polynomial.eval_map, h1, Polynomial.scaleRoots_eval_mul, hP, Polynomial.eval_map, h, mul_zero]
  refine ⟨⟨Q, h3, h4⟩, ?_⟩
  have h5 := minpoly.min ℚ ((q : ℂ) ^ X * x) (h3.map (algebraMap ℤ ℚ)) (by rw [Polynomial.aeval_map_algebraMap]; exact h4)
  refine (Polynomial.natDegree_le_natDegree h5).trans ?_
  rw [h3.natDegree_map, h2, Polynomial.natDegree_scaleRoots, hd]
theorem w429451 {ι : Type} (x : ι → ℂ) {X : ℕ} (h : ∀ i, IsIntegral ℚ (x i) ∧ (minpoly ℚ (x i)).natDegree ≤ X)
    (s : Finset ι) : ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ Module.finrank ℚ k ≤ X ^ s.card ∧
      ∀ i ∈ s, x i ∈ k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨k, a, b, c⟩ := ih
    have := IntermediateField.adjoin.finiteDimensional (h i).1
    refine ⟨k ⊔ IntermediateField.adjoin ℚ {x i}, inferInstance, ?_, fun j hj => ?_⟩
    · rw [Finset.card_insert_of_notMem hi, pow_succ]
      refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul b ?_)
      rw [IntermediateField.adjoin.finrank (h i).1]; exact (h i).2
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact (le_sup_right : _ ≤ k ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ _)
      · exact (le_sup_left : k ≤ k ⊔ _) (c j hj)
theorem w625226 (H : ∀ L : Subfield ℂ, Countable L → ∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y)
    {E : Type} [Field E] [Countable E] (f f' : E →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = f' x := by
  obtain ⟨σ, h⟩ := H f.fieldRange f.rangeRestrictField_bijective.2.countable
    (f'.comp (RingEquiv.ofBijective _ f.rangeRestrictField_bijective).symm.toRingHom)
  refine ⟨σ, fun x => (h (RingEquiv.ofBijective _ f.rangeRestrictField_bijective x)).trans ?_⟩
  exact congrArg f' (RingEquiv.symm_apply_apply _ x)
theorem w019776 {σ L : Type} [Finite σ] [Field L] [CharZero L] [IsAlgClosed L] {T : σ → L}
    (h : IsTranscendenceBasis ℚ T) : Countable L :=
  Cardinal.mk_le_aleph0_iff.1 ((IsAlgClosed.cardinal_le_max_transcendence_basis' T h).trans (by simp))
theorem w962675 {W : ℝ} (hW : 2 ≤ W) (n : ℕ) : (n : ℝ) ≤ W ^ n :=
  le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ (by norm_num) hW n)
theorem w571527 {W a b : ℝ} (hW : 2 ≤ W) {m n : ℕ} (h : a ≤ W ^ m) (h' : b ≤ W ^ n) : a + b ≤ W ^ (m + n + 1) := by
  have h1 : W ^ m ≤ W ^ (m + n) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : W ^ n ≤ W ^ (m + n) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : 0 ≤ W ^ (m + n) := by positivity
  rw [pow_succ]; nlinarith
theorem w019502 {W a b : ℝ} (hW : 2 ≤ W) {m n : ℕ} (h0 : 0 ≤ b) (h : a ≤ W ^ m) (h' : b ≤ W ^ n) : a * b ≤ W ^ (m + n) := by
  rw [pow_add]; exact mul_le_mul h h' h0 (by positivity)
theorem w943659 {W a : ℝ} {m : ℕ} (h0 : 0 ≤ a) (h : a ≤ W ^ m) (n : ℕ) : a ^ n ≤ W ^ (m * n) := by
  rw [pow_mul]; exact pow_le_pow_left₀ h0 h n
theorem w369498 {W a : ℝ} (hW : 2 ≤ W) {m n : ℕ} (h : a ≤ W ^ m) (h' : m ≤ n) : a ≤ W ^ n :=
  h.trans (pow_le_pow_right₀ (by linarith) h')

end w810138.w994896
