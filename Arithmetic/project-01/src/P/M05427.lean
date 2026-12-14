import Mathlib

set_option autoImplicit false
noncomputable section
namespace w803620.w301416
open MvPolynomial Set IntermediateField

section
variable {k K L ν : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

def w997872 (S : Set (MvPolynomial ν k)) (ξ : ν → L) : Prop :=
  ∀ P : MvPolynomial ν k, aeval ξ P = 0 ↔ ∀ x : ν → k, (∀ A ∈ S, aeval x A = 0) → aeval x P = 0

theorem w331700 (j : K →ₐ[k] L) (ξ : ν → K) (P : MvPolynomial ν k) : aeval (j ∘ ξ) P = 0 ↔ aeval ξ P = 0 := by
  rw [← map_eq_zero j, comp_aeval_apply]; rfl

theorem w814753 [IsAlgClosed k] [Finite ν] {S : Set (MvPolynomial ν k)} {P : MvPolynomial ν k}
    (h : ∀ x : ν → k, (∀ A ∈ S, aeval x A = 0) → aeval x P = 0) {η : ν → L} (hη : ∀ A ∈ S, aeval η A = 0) : aeval η P = 0 := by
  obtain ⟨n, hn⟩ : P ∈ (Ideal.span S).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    exact fun x m => h x fun A a => m A (Ideal.subset_span a)
  exact eq_zero_of_pow_eq_zero ((map_pow _ P n).symm.trans
    ((Ideal.span_le (I := RingHom.ker (aeval η : MvPolynomial ν k →ₐ[k] L))).2 hη hn))

theorem hom {ξ : ν → K} (top : adjoin k (range ξ) = ⊤) {η : ν → L} (h : ∀ P : MvPolynomial ν k, aeval ξ P = 0 ↔ aeval η P = 0) :
    ∃ j : K →ₐ[k] L, j ∘ ξ = η := by
  let A := (aeval ξ : MvPolynomial ν k →ₐ[k] K).range
  have : IsFractionRing A K := .of_field A K fun z => by
    obtain ⟨r, s, e⟩ := (mem_adjoin_range_iff k ξ z).1 (top.ge trivial)
    exact ⟨⟨_, r, rfl⟩, ⟨_, s, rfl⟩, e⟩
  let φ : A →ₐ[k] L := AlgHom.liftOfSurjective _ (AlgHom.rangeRestrict_surjective _) (aeval η) fun P p => (h P).1 (congrArg Subtype.val p)
  have e (P) : φ ⟨_, P, rfl⟩ = aeval η P := AlgHom.liftOfSurjective_apply _ _ _ _ P
  have inj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun ⟨_, P, p⟩ z => by
    subst p
    exact Subtype.ext ((h P).2 ((e P).symm.trans z))
  refine ⟨IsFractionRing.liftAlgHom inj, funext fun i => ?_⟩
  exact (congrArg _ (aeval_X ξ i).symm).trans ((IsFractionRing.lift_algebraMap inj ⟨_, X i, rfl⟩).trans ((e _).trans (aeval_X _ _)))

theorem w738447 (w : ν → L) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (j : K →ₐ[k] L) (y : ν → K), adjoin k (range y) = ⊤ ∧ j ∘ y = w :=
  ⟨adjoin k (range w), _, _, val _, fun i => ⟨w i, subset_adjoin k _ ⟨i, rfl⟩⟩, lift_injective _ (by
    rw [lift_adjoin, lift_top, ← range_comp]; rfl), rfl⟩

theorem w281695 [IsAlgClosed k] (a : K) (h : IsAlgebraic k a) : a ∈ (⊥ : IntermediateField k K) :=
  mem_bot.2 (minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))

theorem w909611 [Finite ν] {ξ : ν → K} (top : adjoin k (range ξ) = ⊤) :
    ∃ (κ : Type) (_ : Fintype κ) (e : κ → ν), e.Injective ∧ IsTranscendenceBasis k (ξ ∘ e) := by
  have := isAlgebraic_adjoin_iff_top.1
    (⟨fun x => isAlgebraic_algebraMap (⟨x, top.ge trivial⟩ : adjoin k (range ξ))⟩ : Algebra.IsAlgebraic (adjoin k (range ξ)) K)
  obtain ⟨t, a, b⟩ := exists_isTranscendenceBasis_subset (R := k) (range ξ)
  choose e he using fun x : t => a x.2
  exact ⟨t, ((finite_range ξ).subset a).fintype, e, fun x y z => Subtype.ext (by rw [← he, z, he]), by rwa [show ξ ∘ e = _ from funext he]⟩

theorem w533037 {κ : Type} {ξ : ν → K} (top : adjoin k (range ξ) = ⊤) {y : κ → K} (i : AlgebraicIndependent k y)
    (a : ∀ j, ¬ AlgebraicIndependent k fun o : Option κ => o.elim (ξ j) y) : IsTranscendenceBasis k y := by
  refine i.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun x => ?_⟩
  have m : x ∈ adjoin k (range ξ) := top.ge trivial
  induction m using adjoin_induction with
  | mem x m =>
    obtain ⟨j, rfl⟩ := m
    exact not_not.1 fun t => a j (AlgebraicIndependent.option_iff.2 ⟨i, t⟩)
  | algebraMap c => exact isAlgebraic_algebraMap (algebraMap k (Algebra.adjoin k (range y)) c)
  | add _ _ _ _ p q => exact p.add q
  | inv _ _ p => exact p.inv
  | mul _ _ _ _ p q => exact p.mul q

variable {F : Type} [Field F] [Algebra k F] [Algebra F L] [IsScalarTower k F L] [IsAlgClosed k] [Finite ν] {S : Set (MvPolynomial ν k)}

theorem w997872.v163401 {ξ : ν → L} (h : w997872 (MvPolynomial.map (algebraMap k F) '' S) ξ) : w997872 S ξ := fun P => by
  refine ⟨fun p x hx => ?_, fun p => w814753 p fun A a => (aeval_map_algebraMap F ξ A).symm.trans ((h _).2 fun x m => m _ ⟨A, a, rfl⟩)⟩
  have e (A : MvPolynomial ν k) : aeval (algebraMap k F ∘ x) (MvPolynomial.map (algebraMap k F) A) = 0 ↔ aeval x A = 0 := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, map_eq_zero]
  exact (e P).1 ((h _).1 ((aeval_map_algebraMap F ξ P).trans p) _ (forall_mem_image.2 fun A a => (e A).2 (hx A a)))

theorem w997872.ext [IsAlgClosed F] {ξ : ν → K} (h : w997872 S ξ) (j : K →ₐ[k] L)
    (li : ∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ)) :
    w997872 (MvPolynomial.map (algebraMap k F) '' S) (j ∘ ξ) := fun P => by
  refine ⟨fun p x hx => ?_, fun p => w814753 p (forall_mem_image.2 fun A a => (aeval_map_algebraMap F _ A).trans
    ((w331700 j ξ A).2 ((h A).2 fun x m => m A a)))⟩
  let φ₀ : (aeval ξ : MvPolynomial ν k →ₐ[k] K).range →ₐ[k] F := AlgHom.liftOfSurjective _ (AlgHom.rangeRestrict_surjective _) (aeval x)
    fun Q q => w814753 ((h Q).1 (congrArg Subtype.val q)) fun A a => (aeval_map_algebraMap F x A).symm.trans (hx _ ⟨A, a, rfl⟩)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (p := Subalgebra.toSubmodule (aeval ξ : MvPolynomial ν k →ₐ[k] K).range) φ₀.toLinearMap
  have e (Q : MvPolynomial ν k) : φ (aeval ξ Q) = aeval x Q :=
    (DFunLike.congr_fun hφ ⟨_, Q, rfl⟩).trans (show φ₀ ⟨_, Q, rfl⟩ = aeval x Q from AlgHom.liftOfSurjective_apply _ _ _ _ Q)
  let b := Module.Basis.ofVectorSpace k K
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 (li _ b b.linearIndependent))
  let Φ := (Finsupp.linearCombination F (φ ∘ b)).comp g
  have e' : (Φ.restrictScalars k).comp j.toLinearMap = φ := b.ext fun i => by
    have := DFunLike.congr_fun hg (Finsupp.single i 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, Function.comp_apply, LinearMap.id_apply] at this
    simp [Φ, this]
  have : Φ (aeval (j ∘ ξ) P) = aeval x P := by
    clear p
    induction P using MvPolynomial.induction_on' with
    | monomial α c =>
      have : monomial α c = c • MvPolynomial.map (algebraMap k F) (monomial α 1) := by simp [smul_monomial]
      rw [this, map_smul, map_smul, map_smul, aeval_map_algebraMap, aeval_map_algebraMap, ← e, ← e']
      exact congrArg (fun z => c • Φ z) (comp_aeval_apply ξ j _).symm
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  rw [← this, p, map_zero]
end

section
variable {Q k k' ι ν : Type} [Field Q] [Field k] [Field k'] [Algebra Q k] [Algebra Q k']

def v034202 (c : ι → k) : MvPolynomial (ι ⊕ ν) Q →ₐ[Q] MvPolynomial ν k := aeval (Sum.elim (C ∘ c) X)

theorem w902159 (c : ι → k) (x : ν → k) (A : MvPolynomial (ι ⊕ ν) Q) : aeval x (v034202 c A) = aeval (Sum.elim c x) A :=
  DFunLike.congr_fun (algHom_ext (f := ((aeval x : MvPolynomial ν k →ₐ[k] k).restrictScalars Q).comp (v034202 c)) fun i => by
    cases i <;> simp [v034202]) A

theorem w746789 (φ : k →ₐ[Q] k') (c : ι → k) (A : MvPolynomial (ι ⊕ ν) Q) : MvPolynomial.map (φ : k →+* k') (v034202 c A) = v034202 (φ ∘ c) A :=
  DFunLike.congr_fun (algHom_ext (f := (mapAlgHom φ).comp (v034202 c)) fun i => by cases i <;> simp [v034202]) A

theorem v379560 {K M : Type} [Field K] [Field M] [Algebra Q K] [Algebra K M] [Algebra Q M] [IsScalarTower Q K M] [Algebra.IsAlgebraic K M]
    [IsAlgClosed k] (j : K →ₐ[Q] k) : ∃ φ : M →ₐ[Q] k, ∀ a, φ (algebraMap K M a) = j a := by
  let := j.toRingHom.toAlgebra
  have : IsScalarTower Q K k := .of_algebraMap_eq fun a => (j.commutes a).symm
  exact ⟨(IsAlgClosed.lift : M →ₐ[K] k).restrictScalars Q, fun a => (IsAlgClosed.lift : M →ₐ[K] k).commutes a⟩

theorem v927822 [IsAlgClosed k] [IsAlgClosed k'] {c : ι → k} {c' : ι → k'} (h : ∀ P : MvPolynomial ι Q, aeval c P = 0 ↔ aeval c' P = 0) :
    ∃ (M : Type) (_ : Field M) (_ : IsAlgClosed M) (_ : Algebra Q M) (z : ι → M) (φ : M →ₐ[Q] k) (φ' : M →ₐ[Q] k'), φ ∘ z = c ∧ φ' ∘ z = c' := by
  obtain ⟨K, _, _, j, y, top, rfl⟩ := w738447 (k := Q) c
  obtain ⟨j', rfl⟩ := hom top fun P => (w331700 j y P).symm.trans (h P)
  obtain ⟨φ, e⟩ := v379560 (M := AlgebraicClosure K) j
  obtain ⟨φ', e'⟩ := v379560 (M := AlgebraicClosure K) j'
  exact ⟨AlgebraicClosure K, _, inferInstance, _, algebraMap K _ ∘ y, φ, φ', funext fun i => e _, funext fun i => e' _⟩

variable (Q ι) in
theorem w317477 [Finite ι] : ∃ (M : Type) (_ : Field M) (_ : IsAlgClosed M) (_ : Algebra Q M), ∀ (k : Type) [Field k] [Algebra Q k] (c : ι → k),
    ∃ c' : ι → M, ∀ P : MvPolynomial ι Q, aeval c P = 0 ↔ aeval c' P = 0 := by
  let M := AlgebraicClosure (FractionRing (MvPolynomial ι Q))
  obtain ⟨z, hz⟩ : ∃ z : ι → M, AlgebraicIndependent Q z := ⟨_, ((algebraicIndependent_X ι Q).map'
    (f := IsScalarTower.toAlgHom Q _ (FractionRing (MvPolynomial ι Q))) (IsFractionRing.injective _ _)).map'
      (f := IsScalarTower.toAlgHom Q _ M) (RingHom.injective _)⟩
  refine ⟨M, inferInstance, inferInstance, inferInstance, fun k _ _ c => ?_⟩
  obtain ⟨K, _, _, j, y, top, rfl⟩ := w738447 (k := Q) c
  obtain ⟨κ, _, e, inj, b⟩ := w909611 top
  have := b.isAlgebraic_field
  obtain ⟨φ, -⟩ := v379560 (M := K) ((val _).comp ((b.1.aevalEquivField.symm.trans (hz.comp e inj).aevalEquivField).toAlgHom))
  exact ⟨φ ∘ y, fun P => (w331700 j y P).trans (w331700 φ y P).symm⟩
end

theorem v129857 {F A B : Type} [Field F] [IsAlgClosed F] [CommRing A] [CommRing B] [Algebra F A] [Algebra A B] [Algebra F B]
    [IsScalarTower F A B] [Algebra.IsIntegral A B] (inj : Function.Injective (algebraMap A B)) (φ : A →ₐ[F] F) :
    ∃ ψ : B →ₐ[F] F, ∀ a, ψ (algebraMap A B a) = φ a := by
  have := RingHom.ker_isMaximal_of_surjective φ fun c => ⟨_, φ.commutes c⟩
  obtain ⟨N, _, hN⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) (RingHom.ker φ)
    (((RingHom.injective_iff_ker_eq_bot _).1 inj).trans_le bot_le)
  have e (a) : Ideal.Quotient.mk N (algebraMap A B a) = algebraMap F _ (φ a) := by
    rw [IsScalarTower.algebraMap_apply F B, IsScalarTower.algebraMap_apply F A B, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq, ← map_sub,
      ← Ideal.mem_comap, ← Ideal.under_def, hN, RingHom.mem_ker, map_sub, φ.commutes]
    exact sub_self _
  have : Algebra.IsAlgebraic F (B ⧸ N) := ⟨fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ((Algebra.IsIntegral.isIntegral (R := A) x).map_of_comp_eq (φ : A →+* F) _ (RingHom.ext fun a => (e a).symm)).isAlgebraic⟩
  exact ⟨(IsAlgClosed.lift : (B ⧸ N) →ₐ[F] F).comp (Ideal.Quotient.mkₐ F N), fun a =>
    (congrArg (IsAlgClosed.lift : (B ⧸ N) →ₐ[F] F) (e a)).trans (AlgHom.commutes _ _)⟩

theorem v111333 {ι : Type} [Finite ι] (p : Ideal (MvPolynomial ι ℚ)) (h : p.IsPrime) :
    ∃ s : ℕ → MvPolynomial ι ℚ, (∀ n, s n ∉ p) ∧ ∀ P ∉ p, ∃ m, ∀ n, m ≤ n → P ∣ s n := by
  have : Countable (MvPolynomial ι ℚ) := (basisMonomials ι ℚ).repr.injective.countable
  have : Nonempty {s // s ∉ p} := ⟨⟨1, (Ideal.ne_top_iff_one p).1 h.ne_top⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {s // s ∉ p}
  refine ⟨fun n => ∏ m ∈ Finset.range (n + 1), (e m).1, fun n z => ?_, fun P m => ?_⟩
  · obtain ⟨m, -, q⟩ := Ideal.IsPrime.prod_mem_iff.1 z
    exact (e m).2 q
  · obtain ⟨m, q⟩ := he ⟨P, m⟩
    exact ⟨m, fun n l => (congrArg Subtype.val q).symm.dvd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le l)))⟩

end w803620.w301416
