import P.M38759
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

noncomputable section
namespace w803620.w719281
open IntermediateField w740347.w196953.J Set
open scoped IntermediateField.algebraAdjoinAdjoin
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem v709014 {z : σ → K} (h : IsTranscendenceBasis k z) : Algebra.IsSeparable (adjoin k (range z)) K := by
  have := h.isAlgebraic_field
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  infer_instance

open MvPolynomial in
theorem w979282 [DecidableEq σ] {z : σ → K} (h : IsTranscendenceBasis k z) :
    ∃ D : σ → Derivation k K K, ∀ a b, D a (z b) = if a = b then 1 else 0 := by
  let R := Algebra.adjoin k (range z)
  have := v709014 h
  have : Algebra.FormallyEtale R (adjoin k (range z)) := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale (adjoin k (range z)) K := .of_isSeparable _ _
  have : Algebra.FormallyEtale R K := .comp R (adjoin k (range z)) K
  have b := KaehlerDifferential.isBaseChange_of_formallyEtale k R K
  have e : ∀ r : R, aeval z (h.1.aevalEquiv.symm r) = algebraMap R K r := fun r => by
    rw [← h.1.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
  let d : σ → Derivation k R K := fun a => .mk' ((aeval z : MvPolynomial σ k →ₐ[k] K).toLinearMap ∘ₗ
    (pderiv a : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)).toLinearMap ∘ₗ h.1.aevalEquiv.symm.toLinearMap) fun r s => by
      show aeval z (pderiv a (h.1.aevalEquiv.symm (r * s))) =
        r • aeval z (pderiv a (h.1.aevalEquiv.symm s)) + s • aeval z (pderiv a (h.1.aevalEquiv.symm r))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, e, e, Algebra.smul_def,
        Algebra.smul_def]
  refine ⟨fun a => (b.lift (d a).liftKaehlerDifferential).compDer (KaehlerDifferential.D k K), fun a c => ?_⟩
  have u : z c = algebraMap R K (h.1.aevalEquiv (X c)) := by rw [h.1.algebraMap_aevalEquiv, aeval_X]
  show b.lift (d a).liftKaehlerDifferential (KaehlerDifferential.D k K (z c)) = _
  rw [u, ← KaehlerDifferential.map_D k k R K, b.lift_eq, Derivation.liftKaehlerDifferential_comp_D]
  show aeval z (pderiv a (h.1.aevalEquiv.symm (h.1.aevalEquiv (X c)))) = _
  rw [AlgEquiv.symm_apply_apply, pderiv_X, Pi.single_apply]
  by_cases q : a = c
  · simp [q]
  · simp [q, Ne.symm q]

theorem w689368 {z : σ → K} (h : IsTranscendenceBasis k z) {δ δ' : Derivation k K K} (e : ∀ b, δ (z b) = δ' (z b)) :
    δ = δ' := by
  have := v709014 h
  refine Derivation.ext fun a => sub_eq_zero.1 (w836126 (δ - δ') (range z) ?_ a)
  rintro _ ⟨b, rfl⟩
  exact sub_eq_zero.2 (e b)

variable [Fintype σ] [DecidableEq σ]

theorem w616108 {z : σ → K} (h : IsTranscendenceBasis k z) {D' : σ → Derivation k K K}
    (du : ∀ a b, D' a (z b) = if a = b then 1 else 0) (D : σ → Derivation k K K) (u : σ → K) :
    w707046 D u = w707046 D z * w707046 D' u := by
  have := v709014 h
  exact w375084 du (AlgHom.id k K) D u

omit [CharZero k] in
theorem w760508 {z : σ → K} {D : σ → Derivation k K K} (du : ∀ a b, D a (z b) = if a = b then 1 else 0) : w707046 D z = 1 := by
  rw [w707046, ← Matrix.det_one (n := σ)]
  exact congrArg _ (Matrix.ext fun a b => (du a b).trans Matrix.one_apply.symm)

theorem w833129 {z z' : σ → K} (h : IsTranscendenceBasis k z) {D : σ → Derivation k K K}
    (du : ∀ a b, D a (z' b) = if a = b then 1 else 0) : w707046 D z ≠ 0 := by
  obtain ⟨D', w069959⟩ := w979282 h
  exact left_ne_zero_of_mul_eq_one ((w616108 h w069959 D z').symm.trans (w760508 du))

section rel
variable {F L τ : Type} [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Fintype τ]
  [DecidableEq τ] {z : σ → L} {D : σ → Derivation k L L} {D' : τ → Derivation F L L} {e : τ ↪ σ}

def v874003 (e : τ ↪ σ) : τ ⊕ {i // i ∉ range e} ≃ σ :=
  ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (@Equiv.sumCompl _ (· ∈ range e) (Classical.decPred _))

def w392085 (e : τ ↪ σ) (z : σ → L) (u : τ → L) : σ → L := Sum.elim u (fun b : {i // i ∉ range e} => z b.1) ∘ (v874003 e).symm

omit [Field L] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] in
theorem w526765 (u : τ → L) (x : τ ⊕ {i // i ∉ range e}) : w392085 e z u (v874003 e x) = Sum.elim u (fun b : {i // i ∉ range e} => z b.1) x :=
  congrArg _ ((v874003 e).symm_apply_apply x)

omit [Fintype σ] [Fintype τ] in
theorem v772921 (tb : IsTranscendenceBasis k z) (du : ∀ a b, D a (z b) = if a = b then 1 else 0)
    (w069959 : ∀ a b, D' a ((z ∘ e) b) = if a = b then 1 else 0) (hF : ∀ i ∉ range e, z i ∈ range (algebraMap F L)) (i : τ)
    (a : L) : D (e i) a = D' i a := by
  have : D (e i) = (D' i).restrictScalars k := w689368 tb fun b => by
    rw [du, Derivation.restrictScalars_apply]
    by_cases hb : b ∈ range e
    · obtain ⟨j, rfl⟩ := hb
      rw [show z (e j) = (z ∘ e) j from rfl, w069959]
      simp
    · obtain ⟨f, hf⟩ := hF b hb
      rw [← hf, Derivation.map_algebraMap, if_neg fun q => hb ⟨i, q⟩]
  rw [this]
  rfl

omit [CharZero k] [Algebra k F] [IsScalarTower k F L] in
theorem w008743 (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (w412269 : ∀ i a, D (e i) a = D' i a) (u : τ → L) :
    w707046 D (w392085 e z u) = w707046 D' u := by
  classical
  rw [w707046, ← Matrix.det_submatrix_equiv_self (v874003 e)]
  have : (Matrix.of fun a b => D a (w392085 e z u b)).submatrix (v874003 e) (v874003 e) =
      Matrix.fromBlocks (Matrix.of fun a b => D' a (u b)) 0 (Matrix.of fun a b => D a.1 (u b)) 1 := by
    ext x y
    rw [Matrix.submatrix_apply, Matrix.of_apply, w526765]
    rcases x with i | a <;> rcases y with j | b
    · exact w412269 i _
    · exact (du (e i) b.1).trans (if_neg fun q => b.2 ⟨i, q⟩)
    · rfl
    · refine (du a.1 b.1).trans ?_
      simp [Matrix.one_apply, Subtype.ext_iff]
  rw [this, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, w707046]

omit [CharZero k] [DecidableEq σ] [DecidableEq τ] in
theorem w731587 (tb : IsTranscendenceBasis k z) (w995763 : IsTranscendenceBasis F (z ∘ e)) (y : {i // i ∉ range e} → F)
    (hy : ∀ b, algebraMap F L (y b) = z b.1) : IsTranscendenceBasis k y := by
  have w465623 : AlgebraicIndependent k y := .of_comp (IsScalarTower.toAlgHom k F L) (by
    rw [show (IsScalarTower.toAlgHom k F L) ∘ y = z ∘ Subtype.val from funext hy]
    exact tb.1.comp _ Subtype.val_injective)
  refine w465623.isTranscendenceBasis_of_trdeg_le_of_finite ?_
  have t := trdeg_add_eq k F (A := L)
  rw [← tb.cardinalMk_eq_trdeg, ← w995763.cardinalMk_eq_trdeg, ← Cardinal.mk_congr (v874003 e), Cardinal.mk_sum, Cardinal.lift_id,
    Cardinal.lift_id, add_comm (Cardinal.mk τ)] at t
  exact (Cardinal.eq_of_add_eq_add_right t (Cardinal.lt_aleph0_of_finite τ)).le

theorem w152799 (tb : IsTranscendenceBasis k z) (w995763 : IsTranscendenceBasis F (z ∘ e))
    (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (w412269 : ∀ i a, D (e i) a = D' i a)
    (hF : ∀ i ∉ range e, z i ∈ range (algebraMap F L)) (O : ValuationSubring L) (o : ∀ c, algebraMap F L c ∈ O)
    (w : τ → L) (w731930 : IsTranscendenceBasis F w)
    (w107538 : ∀ δ : Derivation k L L, (∀ c, δ (algebraMap F L c) ∈ O) → (∀ j, δ (w j) ∈ O) → ∀ a ∈ O, δ a ∈ O)
    (u : σ → L) (hu : ∀ i, u i ∈ O) : O.valuation (w707046 D u) ≤ O.valuation (w707046 D' w) := by
  classical
  choose y hy using fun b : {i // i ∉ range e} => hF b.1 b.2
  have ty := w731587 tb w995763 y hy
  have w589363 : IsTranscendenceBasis k (w392085 e z w) := by
    have := (ty.sumElim_comp w731930).comp_equiv (v874003 e).symm
    rwa [show algebraMap F L ∘ y = fun b => z b.1 from funext hy] at this
  obtain ⟨E, w544493⟩ := w979282 w589363
  obtain ⟨Y, w492105⟩ := w979282 ty
  have m : ∀ a x, E a (Sum.elim w (fun b : {i // i ∉ range e} => z b.1) x) ∈ O := fun a x => by
    rw [← w526765, w544493]
    split_ifs
    · exact one_mem O
    · exact zero_mem O
  have w374330 : ∀ a, ∀ c ∈ O, E a c ∈ O := fun a => w107538 _ (fun c => by
    have := v709014 ty
    have q := v113546 w492105 (IsScalarTower.toAlgHom k F L) (E a) c
    simp only [IsScalarTower.coe_toAlgHom', hy] at q
    rw [q]
    exact sum_mem fun b _ => mul_mem (m a (.inr b)) (o _)) fun j => m a (.inl j)
  rw [w616108 w589363 w544493 D u, w008743 du w412269, map_mul]
  exact mul_le_of_le_one_right' (w597286 u fun s => Finset.prod_le_one' fun b _ =>
    (O.valuation_le_one_iff _).2 (w374330 _ _ (hu b)))
end rel

end w803620.w719281
