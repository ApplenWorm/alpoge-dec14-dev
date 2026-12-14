import Mathlib

noncomputable section

open MvPolynomial IntermediateField

namespace w675311.B.w649985

theorem mono {A B : Type} [Field A] [Field B] (f : A →+* B) {S : Set A} {T : Subring B} (h : ∀ x ∈ S, f x ∈ T) {x : A}
    (a : IsAlgebraic (Subring.closure S) x) : IsAlgebraic T (f x) :=
  a.ringHom_of_comp_eq (f.restrict _ T fun _ m => (Subring.closure_le (t := T.comap f)).2 h m) f
    (fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e))) rfl

def w123946 {L κ : Type} [Field L] (y : κ → L) (x : L) : Prop := ∃ (d : ℕ) (c : ℕ → MvPolynomial κ ℤ), aeval y (c d) ≠ 0 ∧
  ∑ k ∈ Finset.range (d + 1), aeval y (c k) * x ^ k = 0

theorem w436465 {L α β : Type} [Field L] (a : α → L) (b : β → L) (x : L) :
    IsAlgebraic (Subring.closure (Set.range a ∪ Set.range b)) x ↔ w123946 (Sum.elim a b) x := by
  rw [← Set.Sum.elim_range]
  generalize Sum.elim a b = y
  constructor
  · rintro ⟨q, q0, w087246⟩
    have : ∀ k, ∃ c : MvPolynomial _ ℤ, aeval y c = (q.coeff k : L) := fun k =>
      (Subring.closure_le (t := (aeval y : MvPolynomial _ ℤ →ₐ[ℤ] L).toRingHom.range)).2
        (Set.range_subset_iff.2 fun i => ⟨X i, aeval_X y i⟩) (q.coeff k).2
    choose c hc using this
    rw [Polynomial.aeval_eq_sum_range] at w087246
    refine ⟨q.natDegree, c, fun z => Polynomial.leadingCoeff_ne_zero.2 q0 (Subtype.ext ((hc _).symm.trans z)), ?_⟩
    simp only [hc]
    exact w087246
  · rintro ⟨d, c, n, h⟩
    have m : ∀ k, aeval y (c k) ∈ Subring.closure (Set.range y) := fun k =>
      eval₂_mem (fun _ _ => intCast_mem _ _) fun i => Subring.subset_closure ⟨i, rfl⟩
    refine ⟨∑ k ∈ Finset.range (d + 1), Polynomial.monomial k ⟨_, m k⟩, fun z => n ?_, ?_⟩
    · have := congrArg (Polynomial.coeff · d) z
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.self_mem_range_succ,
        ite_true] at this
      exact congrArg Subtype.val this
    · simp only [map_sum, Polynomial.aeval_monomial]
      exact h

theorem w691979 {A B κ : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : κ → A) (c : MvPolynomial κ ℤ) :
    f (aeval y c) = aeval (f ∘ y) c := comp_aeval_apply y f.toIntAlgHom c

theorem v749107 {E B : Type} [Field E] [IsAlgClosed E] [CommRing B] [Algebra E B] [Algebra.FiniteType E B] {I : Ideal B}
    (h : I ≠ ⊤) : ∃ σ : B →ₐ[E] E, ∀ b ∈ I, σ b = 0 := by
  obtain ⟨M, hM, le⟩ := I.exists_le_maximal h
  let _ := Ideal.Quotient.field M
  have : Module.Finite E (B ⧸ M) := finite_of_finite_type_of_isJacobsonRing E _
  exact ⟨(IsAlgClosed.lift : (B ⧸ M) →ₐ[E] E).comp (Ideal.Quotient.mkₐ E M), fun b m =>
    by rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 (le m), map_zero]⟩

theorem w788319 {E B : Type} [Field E] [CharZero E] [IsAlgClosed E] [CommRing B] [IsDomain B] [Algebra E B]
    [Algebra.FiniteType E B] {t : B} (tr : Transcendental E t) : ∃ (c : ℕ) (σ : B →ₐ[E] E), σ t = c := by
  let f := Polynomial.aeval (R := E) t
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower E (Polynomial E) B := .of_algebraMap_eq fun a => (f.commutes a).symm
  have := Algebra.FiniteType.of_restrictScalars_finiteType E (Polynomial E) B
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 (PrimeSpectrum.isConstructible_range_comap
    (f := f.toRingHom) (Algebra.FinitePresentation.of_finiteType.1 this))
  have i := transcendental_iff_injective.1 tr
  obtain ⟨C, m, h1, h2⟩ := Set.mem_iUnion₂.1 (hS.ge ⟨⟨⊥, Ideal.isPrime_bot⟩, rfl⟩)
  have z : ∀ k, C.g k = 0 := fun k => i ((h1 ⟨k, rfl⟩ : f (C.g k) = 0).trans (map_zero f).symm)
  have n : C.f ≠ 0 := fun e => h2 (Set.singleton_subset_iff.2 (e ▸ zero_mem _))
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := (Set.infinite_range_of_injective (Nat.cast_injective (R := E))).exists_notMem_finite
    (Polynomial.finite_setOfPred_isRoot n)
  obtain ⟨Q, hQ⟩ := hS.le (Set.mem_iUnion₂.2 ⟨C, m, (⟨Set.range_subset_iff.2 fun k => (z k).symm ▸ zero_mem _,
    fun e => hc ((PrimeSpectrum.mem_zeroLocus _ _).1 e (Set.mem_singleton C.f))⟩ : (⟨RingHom.ker (Polynomial.evalRingHom (c : E)), RingHom.ker_isPrime _⟩ :
      PrimeSpectrum _) ∈ C.toSet)⟩)
  obtain ⟨σ, hσ⟩ := v749107 (E := E) Q.2.ne_top
  have := hσ _ ((congrArg PrimeSpectrum.asIdeal hQ).ge (show Polynomial.X - Polynomial.C (c : E) ∈
    RingHom.ker (Polynomial.evalRingHom (c : E)) by simp [RingHom.mem_ker]))
  exact ⟨c, σ, by simpa [f, sub_eq_zero] using this⟩

theorem w852032 {k L : Type} [Field k] [Field L] [Algebra k L] {S W : Set L} (h : adjoin k W = ⊤)
    (a : ∀ w ∈ W, IsAlgebraic (Algebra.adjoin k S) w) : Algebra.IsAlgebraic (Algebra.adjoin k S) L := ⟨fun r => by
  induction (h.ge trivial : r ∈ adjoin k W) using adjoin_induction with
  | mem x m => exact a x m
  | algebraMap x => exact isAlgebraic_algebraMap (algebraMap k (Algebra.adjoin k S) x)
  | add x y _ _ s t => exact s.add t
  | inv x _ s => exact s.inv
  | mul x y _ _ s t => exact s.mul t⟩

theorem w666100 {k L : Type} [Field k] [Field L] [Algebra k L] {m n p : ℕ} {τ : Fin p → k} {w : Fin m → L} {η : Fin n → L}
    (h : adjoin k (Set.range w) = ⊤) (a : ∀ i, IsAlgebraic (Subring.closure (Set.range (algebraMap k L ∘ τ) ∪ Set.range η)) (w i)) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range η)) L := w852032 h (Set.forall_mem_range.2 fun i =>
  mono (RingHom.id L) (T := (Algebra.adjoin k (Set.range η)).toSubring) (by
    rintro _ (⟨i, rfl⟩ | m)
    exacts [Subalgebra.algebraMap_mem _ _, Algebra.subset_adjoin m]) (a i))

end w675311.B.w649985
