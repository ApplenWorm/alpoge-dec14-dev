import Mathlib
set_option autoImplicit false

noncomputable section
namespace w258468.w610848
open MvPolynomial TrivSqZeroExt Set
variable {k ι σ : Type} [Field k] [Fintype ι]

theorem v757872 {A : Type} [CommRing A] [Algebra k A] (x : ι → DualNumber A) (F : MvPolynomial ι k) :
    (aeval x F).fst = aeval (fun i => (x i).fst) F ∧ (aeval x F).snd = ∑ i, (x i).snd * aeval (fun i => (x i).fst) (pderiv i F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq_inl']
  | add p q hp hq => simp [hp.1, hp.2, hq.1, hq.2, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    refine ⟨by simp [hp.1], ?_⟩
    have e : ∀ i, (x i).snd * aeval (fun i => (x i).fst) (pderiv i (p * X j)) =
        (if j = i then aeval (fun i => (x i).fst) p * (x i).snd else 0) + (x i).snd * aeval (fun i => (x i).fst) (pderiv i p) * (x j).fst := fun i => by
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> simp <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul, map_mul, aeval_X, DualNumber.snd_mul, hp.1, hp.2]

theorem lift {A : Type} [CommRing A] [Algebra k A] [Algebra.FormallySmooth k A] (a : ι → A) (s : Function.Surjective (aeval a : MvPolynomial ι k →ₐ[k] A)) (ev : A →ₐ[k] k) (w : ι → k)
    (hw : ∀ F : MvPolynomial ι k, aeval a F = 0 → ∑ i, w i * ev (aeval a (pderiv i F)) = 0) :
    ∃ W : ι → A, (∀ i, ev (W i) = w i) ∧ ∀ F : MvPolynomial ι k, aeval a F = 0 → ∑ i, W i * aeval a (pderiv i F) = 0 := by
  let N : Ideal (DualNumber A) :=
    { carrier := {x | x.fst = 0 ∧ ev x.snd = 0}
      add_mem' := fun p q => ⟨by simp [p.1, q.1], by simp [p.2, q.2]⟩
      zero_mem' := ⟨rfl, map_zero _⟩
      smul_mem' := fun c x p => ⟨by simp [p.1], by simp [p.1, p.2]⟩ }
  have n : IsNilpotent N := ⟨2, by
    rw [pow_two]
    exact le_bot_iff.1 (Ideal.mul_le.2 fun x p y q => TrivSqZeroExt.ext (by simp [p.1]) (by simp [p.1, q.1]))⟩
  let x : ι → DualNumber A := fun i => inl (a i) + inr (algebraMap k A (w i))
  have x1 : (fun i => (x i).fst) = a := funext fun i => by simp [x]
  have H : RingHom.ker (aeval a : MvPolynomial ι k →ₐ[k] A).toRingHom ≤ RingHom.ker ((Ideal.Quotient.mkₐ k N).comp (aeval x)).toRingHom := fun F m => by
    have d := v757872 x F
    rw [x1] at d
    refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨d.1.trans m, (congrArg ev d.2).trans ?_⟩
    simpa [x] using hw F m
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_lift N n (AlgHom.liftOfSurjective _ s _ H)
  have m : ∀ i, f (a i) - x i ∈ N := fun i => by
    have := AlgHom.liftOfSurjective_apply _ s _ H (X i)
    rw [← hf] at this
    exact Ideal.Quotient.eq.1 (by simpa using this)
  have f1 : (fun i => (f (a i)).fst) = a := funext fun i => by simpa [x, sub_eq_zero] using (m i).1
  refine ⟨fun i => (f (a i)).snd, fun i => by simpa [x, sub_eq_zero] using (m i).2, fun F e => ?_⟩
  have d := (v757872 (fun i => f (a i)) F).2
  rw [f1, ← comp_aeval_apply, e, map_zero] at d
  exact d.symm

theorem v709014 {R K : Type} [CommRing R] [IsDomain R] [CharZero R] [Field K] [Algebra R K] [FaithfulSMul R K] {x : K} (h : IsAlgebraic R x) :
    ∃ p : Polynomial R, Polynomial.aeval x p = 0 ∧ Polynomial.aeval x p.derivative ≠ 0 := by
  obtain ⟨p, p0, e⟩ := h
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases c : Polynomial.aeval x p.derivative = 0
    swap
    · exact ⟨p, e, c⟩
    have d : p.natDegree ≠ 0 := fun d => p0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero d] at e ⊢
      rw [Polynomial.aeval_C, FaithfulSMul.algebraMap_eq_zero_iff] at e
      rw [e, map_zero])
    exact ih _ (h ▸ Polynomial.natDegree_derivative_lt d) _ (fun z => d (Polynomial.derivative_eq_zero.1 z)) c rfl

variable {K : Type} [Field K] [Algebra k K] [CharZero k]
theorem gen (ξ W : ι → K) (J : σ → ι) (al : Algebra.IsAlgebraic (Algebra.adjoin k (range (ξ ∘ J))) K)
    (h : ∀ F : MvPolynomial ι k, aeval ξ F = 0 → ∑ i, W i * aeval ξ (pderiv i F) = 0) (z : W ∘ J = 0) : W = 0 := by
  funext i
  set R := Algebra.adjoin k (range (ξ ∘ J))
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap k R).injective
  let x : ι → DualNumber K := fun i => inl (ξ i) + inr (W i)
  have x1 : (fun i => (x i).fst) = ξ := funext fun i => by simp [x]
  let E := (aeval x : MvPolynomial ι k →ₐ[k] DualNumber K).range
  have e0 : ∀ y ∈ E, y.fst = 0 → y.snd = 0 := by
    rintro _ ⟨F, rfl⟩ e
    have d := v757872 x F
    rw [x1] at d
    refine d.2.trans ?_
    simpa [x] using h F (d.1.symm.trans e)
  have w274113 : ∀ i, x i ∈ E := fun i => ⟨X i, aeval_X x i⟩
  have w277091 : R ≤ E.comap (inlAlgHom k K K) := Algebra.adjoin_le (range_subset_iff.2 fun a => by
    have e : W (J a) = 0 := congrFun z a
    simpa [x, e] using w274113 (J a))
  obtain ⟨p, p0, p1⟩ := v709014 (al.1 (ξ i))
  have m : Polynomial.aeval (x i) p ∈ E := by
    rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (w277091 (p.coeff j).2) (pow_mem (w274113 i) j)
  have v : ∀ q : Polynomial R, Polynomial.aeval (inl (ξ i) : DualNumber K) q = inl (Polynomial.aeval (ξ i) q) := fun q =>
    Polynomial.aeval_algHom_apply (inlAlgHom R K K) (ξ i) q
  rw [Polynomial.aeval_add_of_sq_eq_zero _ _ _ (by rw [pow_two, inr_mul_inr]), v, v, p0] at m
  simpa [p1] using e0 _ m (by simp)

omit [Fintype ι] [CharZero k] in
theorem v469795 (ξ : ι → K) (top : IntermediateField.adjoin k (range ξ) = ⊤) (z : σ → K) (tb : IsTranscendenceBasis k z) :
    ∃ J : σ → ι, Algebra.IsAlgebraic (Algebra.adjoin k (range (ξ ∘ J))) K := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range ξ)) K := IntermediateField.isAlgebraic_adjoin_iff_top.1
    ⟨fun x => isAlgebraic_algebraMap (⟨x, top ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin k (range ξ))⟩
  obtain ⟨t, s, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (range ξ)
  obtain ⟨e⟩ := Cardinal.eq.1 (tb.cardinalMk_eq ht)
  choose J w513829 using fun a => s (e a).2
  refine ⟨J, ?_⟩
  rw [show ξ ∘ J = (↑) ∘ e from funext w513829, e.surjective.range_comp]
  exact ht.isAlgebraic

theorem v466447 [Fintype σ] (ξ : ι → K) (top : IntermediateField.adjoin k (range ξ) = ⊤) (z : σ → K) (tb : IsTranscendenceBasis k z)
    [Algebra.FormallySmooth k (Algebra.adjoin k (range ξ))] (q : ι → k) (hq : ∀ F : MvPolynomial ι k, aeval ξ F = 0 → aeval q F = 0) :
    ∃ J : σ → ι, ∀ w : ι → k, (∀ F : MvPolynomial ι k, aeval ξ F = 0 → ∑ i, w i * eval q (pderiv i F) = 0) → w ∘ J = 0 → w = 0 := by
  classical
  obtain ⟨J, al⟩ := v469795 ξ top z tb
  set A := Algebra.adjoin k (range ξ)
  let a : ι → A := fun i => ⟨ξ i, Algebra.subset_adjoin (mem_range_self i)⟩
  have va : ∀ F : MvPolynomial ι k, ((aeval a F : A) : K) = aeval ξ F := fun F => comp_aeval_apply a A.val F
  have s : Function.Surjective (aeval a : MvPolynomial ι k →ₐ[k] A) := fun y => by
    obtain ⟨F, e⟩ := (Algebra.adjoin_range_eq_range_aeval k ξ).le y.2
    exact ⟨F, Subtype.ext ((va F).trans e)⟩
  have w276667 : ∀ F : MvPolynomial ι k, aeval a F = 0 ↔ aeval ξ F = 0 := fun F => by rw [← va, ZeroMemClass.coe_eq_zero]
  have H : RingHom.ker (aeval a : MvPolynomial ι k →ₐ[k] A).toRingHom ≤ RingHom.ker (aeval q : MvPolynomial ι k →ₐ[k] k).toRingHom := fun F m => hq F ((w276667 F).1 m)
  let ev := AlgHom.liftOfSurjective _ s _ H
  have w986238 : ∀ F, ev (aeval a F) = eval q F := fun F => (AlgHom.liftOfSurjective_apply _ s _ H F).trans (by rw [aeval_eq_eval])
  let T : (ι → k) → Prop := fun w => ∀ F : MvPolynomial ι k, aeval ξ F = 0 → ∑ i, w i * eval q (pderiv i F) = 0
  obtain ⟨S, hS, w544947⟩ := exists_min_image {S : Finset ι | ∀ w, T w → (∀ i ∈ S, w i = 0) → w = 0} Finset.card (toFinite _)
    ⟨Finset.univ, fun w _ e => funext fun i => e i (Finset.mem_univ i)⟩
  have ex : ∀ j : S, ∃ W : ι → A, (∀ F : MvPolynomial ι k, aeval a F = 0 → ∑ i, W i * aeval a (pderiv i F) = 0) ∧ ev (W j) ≠ 0 ∧ ∀ l : S, j ≠ l → ev (W l) = 0 := fun j => by
    have c := mt (w544947 (S.erase j)) (Finset.card_erase_lt_of_mem j.2).not_ge
    simp only [mem_setOf_eq, not_forall] at c
    obtain ⟨w, t, e, n⟩ := c
    obtain ⟨W, b, d⟩ := lift a s ev w fun F m => by simpa only [w986238] using t F ((w276667 F).1 m)
    refine ⟨W, d, fun o => n (hS w t fun i m => ?_), fun l o => (b l).trans (e _ (Finset.mem_erase.2 ⟨fun r => o (Subtype.ext r.symm), l.2⟩))⟩
    by_cases r : i = j
    · rw [r, ← b, o]
    · exact e i (Finset.mem_erase.2 ⟨r, m⟩)
  choose W t d o using ex
  let M : Matrix S S A := .of fun j l => W j l
  have w069117 : (M.map A.val).det ≠ 0 := fun c => by
    have c' : M.det = 0 := Subtype.ext ((A.val.map_det M).trans c)
    have e : ev.mapMatrix M = Matrix.diagonal fun j => ev (W j j) := by
      ext j l
      by_cases r : j = l
      · subst r; simp [M]
      · simp [M, r, o j l r]
    have := ev.map_det M
    rw [c', map_zero, e, Matrix.det_diagonal] at this
    exact Finset.prod_ne_zero_iff.2 (fun j _ => d j) this.symm
  have li : LinearIndependent K fun (j : S) (b : σ) => (W j (J b) : K) := Fintype.linearIndependent_iff.2 fun c e => by
    have g := gen (k := k) ξ (fun i => ∑ j, c j * W j i) J al (fun F m => ?_) (funext fun b => by simpa using congrFun e b)
    · exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero w069117 (funext fun l => congrFun g l))
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := congrArg A.val (t j F ((w276667 F).2 m))
    simp only [map_sum, map_mul, map_zero, Subalgebra.coe_val, va] at this
    rw [← Finset.mul_sum, this, mul_zero]
  have c := li.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at c
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le c
  refine ⟨Function.extend e (↑) J, fun w t z => hS w t fun i m => ?_⟩
  have := congrFun z (e ⟨i, m⟩)
  rwa [Function.comp_apply, e.injective.extend_apply] at this
end w258468.w610848
