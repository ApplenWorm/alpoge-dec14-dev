import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w740347.w645496
open MvPolynomial
noncomputable section

section
variable {K L σ τ : Type} [Field K] [Field L] [Algebra K L]
def v325187 (l : L →ₗ[K] K) (P : MvPolynomial σ L) : MvPolynomial σ K := ∑ α ∈ P.support, monomial α (l (P.coeff α))
theorem w613353 (l : L →ₗ[K] K) (P : MvPolynomial σ L) (α) : (v325187 l P).coeff α = l (P.coeff α) := by
  classical
  simp only [v325187, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]
theorem w575083 (l : L →ₗ[K] K) (P Q : MvPolynomial σ L) : v325187 l (P + Q) = v325187 l P + v325187 l Q := by
  ext; simp [w613353]
theorem w924197 (l : L →ₗ[K] K) (a : L) : v325187 l (C a : MvPolynomial σ L) = C (l a) := by
  classical
  ext; simp only [w613353, coeff_C]; split_ifs <;> simp
theorem w707144 (l : L →ₗ[K] K) (P : MvPolynomial σ L) (p : MvPolynomial σ K) :
    v325187 l (P * map (algebraMap K L) p) = v325187 l P * p := by
  classical
  ext α
  simp only [w613353, coeff_mul, map_sum, coeff_map]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem w292896 (l : L →ₗ[K] K) (P : MvPolynomial σ L) (i) : v325187 l (P * X i) = v325187 l P * X i := by
  rw [← w707144, map_X]
theorem w198024 (l : L →ₗ[K] K) (p : τ → MvPolynomial σ K) (R : MvPolynomial τ L) :
    v325187 l (aeval (fun i => map (algebraMap K L) (p i)) R) = aeval p (v325187 l R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [w924197]
  | add P Q h1 h2 => rw [map_add, w575083, w575083, map_add, h1, h2]
  | mul_X P i h => rw [map_mul, aeval_X, w707144, h, w292896, map_mul, aeval_X]
theorem w784272 (l : L →ₗ[K] K) (z : σ → K) (R : MvPolynomial σ L) :
    l (eval (fun i => algebraMap K L (z i)) R) = eval z (v325187 l R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [w924197]
  | add P Q h1 h2 => rw [map_add, map_add, w575083, map_add, h1, h2]
  | mul_X P i h => rw [eval_mul, eval_X, w292896, eval_mul, eval_X, mul_comm, ← Algebra.smul_def, map_smul, h, smul_eq_mul, mul_comm]
theorem v003604 (I : Ideal (MvPolynomial σ K)) (P : MvPolynomial σ L) :
    P ∈ I.map (map (algebraMap K L)) ↔ ∀ l : L →ₗ[K] K, v325187 l P ∈ I := by
  classical
  refine ⟨fun h l => ?_, fun h => ?_⟩
  · suffices ∀ Q, v325187 l (Q * P) ∈ I by simpa using this 1
    induction h using Submodule.span_induction with
    | mem x hx => obtain ⟨p, hp, rfl⟩ :=    hx; exact fun Q => w707144 l Q p ▸ I.mul_mem_left _ hp
    | zero => intro Q; rw [mul_zero, ←      C_0, w924197, map_zero, C_0]; exact I.zero_mem
    | add x y _ _ h1 h2 => intro Q; rw      [mul_add, w575083]; exact I.add_mem (h1 Q) (h2 Q)
    | smul a x _ h => intro Q; rw [smul_eq_mul, ← mul_assoc]; exact h _
  · let B := Module.Basis.ofVectorSpace K L
    have e : P = ∑ β ∈ P.support.biUnion fun α => (B.repr (P.coeff α)).support,
        C (B β) * map (algebraMap K L) (v325187 (B.coord β) P) := by
      ext α
      simp only [coeff_sum, coeff_C_mul, coeff_map, w613353, Module.Basis.coord_apply]
      by_cases hα : α ∈ P.support
      · conv_lhs => rw [← B.linearCombination_repr (P.coeff α), Finsupp.linearCombination_apply,
          Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun α => (B.repr (P.coeff α)).support) hα)
            (fun i a => a • B i) (fun _ _ => zero_smul _ _)]
        exact Finset.sum_congr rfl fun β _ => by rw [Algebra.smul_def, mul_comm]
      · simp [notMem_support_iff.1 hα]
    rw [e]
    exact Ideal.sum_mem _ fun β _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h _))
theorem v466605 (I : Ideal (MvPolynomial σ K)) : (I.map (map (algebraMap K L))).comap (map (algebraMap K L)) = I := by
  refine le_antisymm (fun p hp => ?_) Ideal.le_comap_map
  obtain ⟨l, hl⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap K L).injective)
  have l1 : l 1 = 1 := by simpa using LinearMap.congr_fun hl 1
  have := (v003604 I _).1 hp l
  rwa [← one_mul (map _ p), w707144, ← C_1, w924197, l1, C_1, one_mul] at this
theorem w753052 [IsAlgClosed K] [Finite σ] (I : Ideal (MvPolynomial σ K)) (hI : I.IsPrime) :
    (I.map (map (algebraMap K L))).IsPrime := by
  refine ⟨fun e => hI.ne_top (by rw [← v466605 (L := L) I, e, Ideal.comap_top]), fun {P Q} h => ?_⟩
  by_contra hn
  simp only [not_or, v003604, not_forall] at hn
  obtain ⟨⟨l, hl⟩, m, hm⟩ := hn
  have hf : v325187 l P * v325187 m Q ∉ I := fun e => (hI.mem_or_mem e).elim hl hm
  have h1 := vanishingIdeal_zeroLocus_eq_radical (K := K) I
  rw [hI.isRadical.radical] at h1
  rw [← h1, mem_vanishingIdeal_iff] at hf
  refine hf fun z hz => ?_
  have h2 : I.map (map (algebraMap K L)) ≤ RingHom.ker (eval fun i => algebraMap K L (z i)) :=
    Ideal.map_le_iff_le_comap.2 fun p hp => by
      have := mem_zeroLocus_iff.1 hz p hp
      rw [Ideal.mem_comap, RingHom.mem_ker, eval_map, ← aeval_def]
      exact (aeval_algebraMap_apply L z p).trans (by rw [this, map_zero])
  have h3 := RingHom.mem_ker.1 (h2 h)
  change eval z _ = 0
  rw [map_mul, ← w784272, ← w784272]
  rcases mul_eq_zero.1 ((map_mul _ _ _).symm.trans h3) with e | e <;> simp [e]
theorem w281695 {Q : Type} [Field Q] [IsAlgClosed Q] [Algebra K Q] [Finite σ] (J : Ideal (MvPolynomial σ K))
    (h : (J.map (map (algebraMap K Q))).IsPrime) : (J.map (map (algebraMap K L))).IsPrime := by
  obtain ⟨L', _, f, g, e⟩ : ∃ (L' : Type) (_ : Field L') (f : Q →+* L') (g : L →+* L'),
      g.comp (algebraMap K L) = f.comp (algebraMap K Q) := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct K L Q)
    exact ⟨_, Ideal.Quotient.field m, (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom,
      (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom,
      congrArg (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap⟩
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  have h1 := w753052 (L := L') _ h
  have e' : (map (σ := σ) (algebraMap Q L')).comp (map (algebraMap K Q)) = (map (algebraMap L L')).comp (map (algebraMap K L)) :=
    RingHom.ext fun p => (map_map _ _ p).trans ((congrArg (map · p) e.symm).trans (map_map _ _ p).symm)
  rw [Ideal.map_map, e', ← Ideal.map_map] at h1
  rw [← v466605 (L := L') (J.map _)]
  exact Ideal.comap_isPrime _ _
theorem w319817 (J : Ideal (MvPolynomial σ K)) (h : (J.map (map (algebraMap K L))).IsPrime) :
    Algebra.trdeg K (MvPolynomial σ K ⧸ J) = Algebra.trdeg L (MvPolynomial σ L ⧸ J.map (map (algebraMap K L))) := by
  have w513829 : J.IsPrime := by rw [← v466605 (L := L) J]; exact Ideal.comap_isPrime _ _
  generalize hI : J.map (map (algebraMap K L)) = I at h
  have hc : I.comap (map (algebraMap K L)) = J := hI ▸ v466605 J
  have : FaithfulSMul K (MvPolynomial σ K ⧸ J) := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨ι, t, ht⟩ := exists_isTranscendenceBasis' K (MvPolynomial σ K ⧸ J)
  choose p hp using fun i => Ideal.Quotient.mk_surjective (t i)
  let φ := Ideal.quotientMap I (map (algebraMap K L)) hc.ge
  have w806037 : Function.Injective φ := Ideal.quotientMap_injective' hc.le
  have ind : AlgebraicIndependent L (φ ∘ t) := algebraicIndependent_iff.2 fun R hR => by
    have h1 : aeval (fun i => map (algebraMap K L) (p i)) R ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [← hR, ← Ideal.Quotient.mkₐ_eq_mk L, ← AlgHom.comp_apply, comp_aeval]
      exact congrArg (aeval · R) (funext fun i => by rw [Function.comp_apply, ← hp]; rfl))
    have h2 : ∀ l : L →ₗ[K] K, v325187 l R = 0 := fun l => algebraicIndependent_iff.1 ht.1 _ (by
      have := Ideal.Quotient.eq_zero_iff_mem.2 (w198024 l p R ▸ (v003604 J _).1 (hI ▸ h1) l)
      rw [← Ideal.Quotient.mkₐ_eq_mk K, ← AlgHom.comp_apply, comp_aeval] at this
      exact (congrArg (aeval · (v325187 l R)) (funext fun i => (hp i).symm)).trans this)
    simpa using (v003604 ⊥ R).2 h2
  have hm : ∀ a ∈ Algebra.adjoin K (Set.range t), φ a ∈ Algebra.adjoin L (Set.range (φ ∘ t)) := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap c =>
      rw [show φ (algebraMap K _ c) = algebraMap L _ (algebraMap K L c) from congrArg (Ideal.Quotient.mk I) (map_C _ c)]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | mul x y _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2
  have alg : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range (φ ∘ t))) (MvPolynomial σ L ⧸ I) := ⟨fun a => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction P using MvPolynomial.induction_on with
    | C a => exact isAlgebraic_algebraMap (R := Algebra.adjoin L (Set.range (φ ∘ t))) ⟨_, Subalgebra.algebraMap_mem _ a⟩
    | add P Q h1 h2 => rw [map_add]; exact h1.add h2
    | mul_X P i h =>
      rw [map_mul, show Ideal.Quotient.mk I (X i) = φ (Ideal.Quotient.mk J (X i)) from
        congrArg (Ideal.Quotient.mk I) (map_X _ i).symm]
      exact h.mul ((ht.isAlgebraic.isAlgebraic _).ringHom_of_comp_eq (φ.restrict _ _ hm) φ
        (fun a b e => Subtype.ext (w806037 (congrArg Subtype.val e))) rfl)⟩
  rw [← ht.cardinalMk_eq_trdeg, (ind.isTranscendenceBasis_iff_isAlgebraic.2 alg).cardinalMk_eq_trdeg]
theorem v768555 (P : MvPolynomial σ L) (h : ∀ α, ∃ a, algebraMap K L a = P.coeff α) :
    ∃ p, map (algebraMap K L) p = P := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap K L).injective)
  refine ⟨v325187 l P, MvPolynomial.ext _ _ fun α => ?_⟩
  obtain ⟨a, ha⟩ := h α
  rw [coeff_map, w613353, ← ha]
  exact congrArg _ (LinearMap.congr_fun hl a)
theorem w070653 [IsAlgClosed L] (x : τ → L) : ∃ (M : Type) (_ : Field M) (_ : IsAlgClosed M) (_ : Algebra K M)
    (e : M →ₐ[K] L) (x' : τ → M), (∀ i, e (x' i) = x i) ∧ Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range x')) M := by
  let E := IntermediateField.adjoin K (Set.range x)
  let M := (algebraicClosure E L).restrictScalars K
  have hx : ∀ i, x i ∈ M := fun i => (algebraicClosure E L).algebraMap_mem ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  refine ⟨M, inferInstance, (algebraicClosure.isAlgClosure E L).isAlgClosed, inferInstance, M.val, fun i => ⟨x i, hx i⟩,
    fun _ => rfl, ⟨fun a => ?_⟩⟩
  have h : IsAlgebraic E (a : L) := mem_algebraicClosure_iff.1 a.2
  have e : E = (IntermediateField.adjoin K (Set.range fun i => (⟨x i, hx i⟩ : M))).map M.val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  generalize IntermediateField.adjoin K (Set.range fun i => (⟨x i, hx i⟩ : M)) = F at e
  clear_value M E
  subst e
  exact (isAlgebraic_ringHom_iff_of_comp_eq (IntermediateField.equivMap F M.val) M.val M.val.injective (by ext; rfl)).1 h
theorem w917704 [CharZero K] {t : τ → L} (hb : IsTranscendenceBasis K t) (x : τ → L) :
    ∃ D : Derivation K L L, ∀ i, D (t i) = x i := by
  let f : MvPolynomial τ K →ₐ[K] L := aeval t
  let g : MvPolynomial τ K →ₐ[K] TrivSqZeroExt L L := aeval fun s => .inl (t s) + .inr (x s)
  have hfg : (TrivSqZeroExt.fstHom K L L).comp g = f := MvPolynomial.algHom_ext fun s => by simp [f, g]
  let _ : Algebra (MvPolynomial τ K) L := f.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial τ K) (TrivSqZeroExt L L) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial τ K) L := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : Algebra.IsAlgebraic (MvPolynomial τ K) L :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hb.1.aevalEquiv (RingEquiv.refl L)
      (RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)).1 hb.isAlgebraic
  let _ := FractionRing.liftAlgebra (MvPolynomial τ K) L
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial τ K)) L :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial τ K)).1 inferInstance
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial τ K)) L
  have := Algebra.FormallySmooth.comp (MvPolynomial τ K) (FractionRing (MvPolynomial τ K)) L
  obtain ⟨φ, h1⟩ : ∃ φ : L →ₐ[MvPolynomial τ K] TrivSqZeroExt L L, ∀ x, (φ x).fst = x :=
    ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ L)
      ⟨(TrivSqZeroExt.fstHom K L L).toRingHom, AlgHom.congr_fun hfg⟩ (fun x => ⟨.inl x, rfl⟩)
      ⟨2, TrivSqZeroExt.kerIdeal_sq L L⟩⟩
  have h2 : ∀ p, φ (f p) = g p := φ.commutes
  refine ⟨Derivation.mk' ⟨⟨fun x => (φ x).snd, fun a b => by simp⟩, fun c x => ?_⟩ fun a b => by simp [h1, mul_comm],
    fun i => ?_⟩
  · have := h2 (algebraMap K _ c)
    rw [f.commutes, g.commutes] at this
    simp [Algebra.smul_def, this, TrivSqZeroExt.algebraMap_eq_inl']
  · change (φ (t i)).snd = x i
    simpa [f, g] using congrArg TrivSqZeroExt.snd (h2 (X i))
theorem w551680 {s : Set L} (hs : s.Finite) (h : Algebra.IsAlgebraic (IntermediateField.adjoin K s) L) :
    ∃ (n : ℕ) (y : Fin n → L), IsTranscendenceBasis K y ∧ ∀ i, y i ∈ s := by
  have : Algebra.IsAlgebraic (Algebra.adjoin K s) L := IntermediateField.isAlgebraic_adjoin_iff_top.1 h
  obtain ⟨t, h1, h2⟩ := exists_isTranscendenceBasis_subset (R := K) s
  have := (hs.subset h1).fintype
  exact ⟨_, _, h2.comp_equiv (Fintype.equivFin t).symm, fun i => h1 (Subtype.prop _)⟩
end

theorem w037336 {L Q : Type} [Field L] [Field Q] (e : L →+* Q) (O : ValuationSubring Q) :
    ∃ φ : (O.comap e).ValueGroup →*₀ O.ValueGroup, Monotone φ ∧ ∀ a, φ ((O.comap e).valuation a) = O.valuation (e a) := by
  have h : ∀ a b, (O.comap e).valuation a ≤ (O.comap e).valuation b → O.valuation (e a) ≤ O.valuation (e b) := fun a b h => by
    obtain ⟨c, rfl⟩ := ((O.comap e).valuation_le_iff a b).1 h
    exact (O.valuation_le_iff _ _).2 ⟨⟨e c, c.2⟩, (map_mul e _ _).symm⟩
  choose s hs using (O.comap e).valuation_surjective
  have k : ∀ a, O.valuation (e (s ((O.comap e).valuation a))) = O.valuation (e a) := fun a =>
    le_antisymm (h _ _ (hs _).le) (h _ _ (hs _).ge)
  refine ⟨⟨⟨fun γ => O.valuation (e (s γ)), by simpa using k 0⟩, by simpa using k 1, fun γ δ => ?_⟩,
    fun γ δ l => h _ _ (by rwa [hs, hs]), k⟩
  simpa [hs] using k (s γ * s δ)

end
end w740347.w645496
