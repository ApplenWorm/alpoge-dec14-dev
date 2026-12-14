import P.M24186

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w873567.A
open Polynomial IntermediateField Module

theorem w498109 {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] {n : ℕ}
    (h : ∀ a : L, (minpoly F a).natDegree ≤ n) : FiniteDimensional F L ∧ finrank F L ≤ n := by
  have r : Module.rank F L ≤ n := rank_le fun s hs => by
    haveI := finiteDimensional_adjoin (K := F) (S := (s : Set L)) fun a _ => Algebra.IsIntegral.isIntegral a
    obtain ⟨θ, hθ⟩ := Field.exists_primitive_element F (adjoin F (s : Set L))
    have := (LinearIndependent.of_comp (v := fun i : s => (⟨i, subset_adjoin _ _ i.2⟩ : adjoin F (s : Set L)))
      (adjoin F (s : Set L)).val.toLinearMap hs).fintype_card_le_finrank
    rw [Fintype.card_coe, ← (Field.primitive_element_iff_minpoly_natDegree_eq F θ).1 hθ, minpoly_eq] at this
    exact this.trans (h _)
  exact ⟨Module.rank_lt_aleph0_iff.1 (r.trans_lt Cardinal.natCast_lt_aleph0), finrank_le_of_rank_le r⟩
theorem ext {B R : Type} [CommRing B] [CommRing R] (e : B →+* R) (he : e.IsIntegral) (ψ : B →+* ℂ)
    (k : ∀ b, e b = 0 → ψ b = 0) : ∃ χ : R →+* ℂ, ∀ b, χ (e b) = ψ b := by
  letI := e.toAlgebra
  haveI : Algebra.IsIntegral B R := ⟨he⟩
  haveI := RingHom.ker_isPrime ψ
  obtain ⟨Q, -, hQ, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker ψ) (⊥ : Ideal R) k
  letI : Algebra (B ⧸ Q.comap (algebraMap B R)) ℂ := (Ideal.Quotient.lift _ ψ fun a ha => c.le ha).toAlgebra
  haveI : IsTorsionFree (B ⧸ Q.comap (algebraMap B R)) ℂ := isTorsionFree_iff_algebraMap_injective.2
    ((Ideal.injective_lift_iff _).2 c.symm)
  haveI : IsTorsionFree (B ⧸ Q.comap (algebraMap B R)) (R ⧸ Q) := isTorsionFree_iff_algebraMap_injective.2
    Ideal.algebraMap_quotient_injective
  exact ⟨(IsAlgClosed.lift : (R ⧸ Q) →ₐ[B ⧸ Q.comap (algebraMap B R)] ℂ).toRingHom.comp (Ideal.Quotient.mk Q),
    fun b => (IsAlgClosed.lift : (R ⧸ Q) →ₐ[B ⧸ Q.comap (algebraMap B R)] ℂ).commutes (Ideal.Quotient.mk _ b)⟩
theorem w276862 {A F Ω : Type} [CommRing A] [Field F] [Field Ω] [Algebra A F] [IsFractionRing A F] [Algebra A Ω] [Algebra F Ω]
    [IsScalarTower A F Ω] {a : A} (a0 : a ≠ 0) {y : Ω} (i : IsIntegral F y) {P : A[X]} (P0 : P ≠ 0) (e : aeval (a • y) P = 0) :
    (minpoly F y).natDegree ≤ P.natDegree := by
  have j := IsFractionRing.injective A F
  rw [← natDegree_scaleRoots _ (algebraMap A F a), ← IsIntegrallyClosed.minpoly_smul ((map_ne_zero_iff _ j).2 a0) i,
    algebraMap_smul]
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ ((aeval_map_algebraMap F _ P).trans e))
    ((Polynomial.map_ne_zero_iff j).2 P0)).trans natDegree_map_le
theorem w826746 {A F Ω : Type} [CommRing A] [IsDomain A] [Field F] [CharZero F] [Field Ω] [Algebra A F] [IsFractionRing A F]
    [Algebra A Ω] [Algebra F Ω] [IsScalarTower A F Ω] [Algebra.IsAlgebraic F Ω] (T : Subalgebra A Ω) {n : ℕ}
    (h : ∀ b ∈ T, ∃ P : A[X], P ≠ 0 ∧ P.natDegree ≤ n ∧ aeval b P = 0) :
    FiniteDimensional F (adjoin F (T : Set Ω)) ∧ finrank F (adjoin F (T : Set Ω)) ≤ n := w498109 fun y => by
  have m : ∀ y ∈ Algebra.adjoin F (T : Set Ω), ∃ a : A, a ≠ 0 ∧ a • y ∈ T := fun y hy => by
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact ⟨1, one_ne_zero, T.smul_mem hy _⟩
    | algebraMap c =>
      obtain ⟨a, b, e⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors A) c
      refine ⟨a, nonZeroDivisors.coe_ne_zero a, ?_⟩
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A F Ω, ← map_mul, ← Algebra.smul_def, ← e,
        ← IsScalarTower.algebraMap_apply]
      exact T.algebraMap_mem b
    | add y z _ _ hy hz =>
      obtain ⟨⟨a, a0, p⟩, b, w277002, q⟩ := And.intro hy hz
      exact ⟨a * b, mul_ne_zero a0 w277002, by
        rw [smul_add, mul_smul, mul_smul, smul_comm]; exact add_mem (T.smul_mem p _) (T.smul_mem q _)⟩
    | mul y z _ _ hy hz =>
      obtain ⟨⟨a, a0, p⟩, b, w277002, q⟩ := And.intro hy hz
      exact ⟨a * b, mul_ne_zero a0 w277002, smul_mul_smul_comm a y b z ▸ mul_mem p q⟩
  obtain ⟨a, a0, p⟩ := m y ((adjoin_toSubalgebra_of_isAlgebraic fun _ _ => Algebra.IsAlgebraic.isAlgebraic _).le y.2)
  obtain ⟨P, p0, p1, p2⟩ := h _ p
  exact minpoly_eq y ▸ (w276862 a0 (Algebra.IsIntegral.isIntegral _) p0 p2).trans p1

section
variable {A₀ A S : Type} [CommRing A₀] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra A₀ A]
  (cl : ∀ a : A, IsIntegral A₀ a → a ∈ Set.range (algebraMap A₀ A))
include cl
theorem v182749 [CommRing S] [IsDomain S] [Algebra A S] [Algebra A₀ S] [IsScalarTower A₀ A S] [FaithfulSMul A S] {r : S}
    (h : IsIntegral A₀ r) : ∃ Q : A₀[X], Q.map (algebraMap A₀ A) = minpoly A r ∧ Q.natDegree = (minpoly A r).natDegree ∧
      Q.Monic ∧ aeval r Q = 0 := by
  have i : IsIntegral A r := h.tower_top
  obtain ⟨p, pm, w855738⟩ := h
  obtain ⟨Q, a, b⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts _).2 fun n => cl _ (isIntegral_coeff_of_dvd p _ pm
    (minpoly.monic i) (minpoly.isIntegrallyClosed_dvd i ((aeval_map_algebraMap A r p).trans w855738)) n)) (minpoly.monic i)
  exact ⟨Q, a, b.1, b.2, by rw [← aeval_map_algebraMap A, a, minpoly.aeval]⟩
variable [IsDomain A₀] [FaithfulSMul A₀ A]
theorem w436037 [CommRing S] [IsDomain S] [Algebra A S] [Algebra A₀ S] [IsScalarTower A₀ A S] [FaithfulSMul A S] {u : S}
    (sat : ∀ a b : A₀, algebraMap A₀ A a ∣ algebraMap A₀ A b → a ∣ b) (i : IsIntegral A u) (al : IsAlgebraic A₀ u) :
    IsIntegral A₀ u := by
  obtain ⟨a, a0, ia⟩ := al.exists_integral_multiple
  have a1 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A₀ A)).2 a0
  obtain ⟨Q, q, -⟩ := v182749 cl ia
  rw [← algebraMap_smul A a u, IsIntegrallyClosed.minpoly_smul a1 i] at q
  obtain ⟨P, p, -, m⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap A₀ A) _).2 fun n => by
    have e := congrArg (·.coeff n) q
    simp only [coeff_map, coeff_scaleRoots, ← map_pow] at e
    obtain ⟨c, hc⟩ := sat _ _ (Dvd.intro_left _ e.symm)
    rw [hc, map_mul, mul_comm, map_pow] at e
    exact ⟨c, mul_right_cancel₀ (pow_ne_zero _ a1) e⟩) (minpoly.monic i)
  exact ⟨P, m, by rw [← aeval_def, ← aeval_map_algebraMap A, p, minpoly.aeval]⟩
theorem low {F F₀ : Type} [Field S] [Algebra A S] [Algebra A₀ S] [IsScalarTower A₀ A S] [FaithfulSMul A S] [Field F] [Algebra A F]
    [IsFractionRing A F] [Algebra F S] [IsScalarTower A F S] [Field F₀] [CharZero F₀] [Algebra A₀ F₀] [IsFractionRing A₀ F₀]
    [Algebra F₀ S] [IsScalarTower A₀ F₀ S] (T : IntermediateField F S) [FiniteDimensional F T] (s : Set S)
    (hs : ∀ a ∈ s, a ∈ T ∧ IsIntegral A₀ a) : FiniteDimensional F₀ (adjoin F₀ s) ∧ finrank F₀ (adjoin F₀ s) ≤ finrank F T := by
  haveI := isAlgebraic_adjoin (K := F₀) fun a ha => (hs a ha).2.tower_top
  have m : ∀ a : A₀, algebraMap A₀ S a ∈ T := fun a => by
    rw [IsScalarTower.algebraMap_apply A₀ A S, IsScalarTower.algebraMap_apply A F S]; exact T.algebraMap_mem _
  have le : (adjoin F₀ s).toSubfield ≤ T.toSubfield := adjoin_le_subfield _ _ (by
    rintro _ ⟨c, rfl⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A₀) c
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact div_mem (m a) (m b)) fun a ha => (hs a ha).1
  refine w498109 fun y => ?_
  have al : IsAlgebraic F₀ y.1 := (Algebra.IsAlgebraic.isAlgebraic y).algebraMap
  obtain ⟨a, a0, ia⟩ := ((IsFractionRing.isAlgebraic_iff A₀ F₀ S).2 al).exists_integral_multiple
  obtain ⟨Q, -, w087246, w105579, w358612⟩ := v182749 cl ia
  have i : IsIntegral A (a • y.1) := ia.tower_top
  have := minpoly.natDegree_le (A := F) (⟨a • y.1, Algebra.smul_def a y.1 ▸ mul_mem (m a) (le y.2)⟩ : T)
  rw [minpoly_eq, minpoly.isIntegrallyClosed_eq_field_fractions' F i, (minpoly.monic i).natDegree_map, ← w087246] at this
  exact minpoly_eq y ▸ (w276862 a0 al.isIntegral w105579.ne_zero w358612).trans this
theorem w318652 (R Ω F F₀ : Type) [CommRing R] [Algebra A R] [Algebra A₀ R] [Field Ω] [Algebra R Ω] [Algebra A Ω] [Algebra A₀ Ω]
    [IsScalarTower A R Ω] [IsScalarTower A₀ R Ω] [IsScalarTower A₀ A Ω] [FaithfulSMul A Ω] [FaithfulSMul R Ω] [Field F]
    [CharZero F] [Algebra A F] [IsFractionRing A F] [Algebra F Ω] [IsScalarTower A F Ω] [Algebra.IsAlgebraic F Ω] [Field F₀]
    [CharZero F₀] [Algebra A₀ F₀] [IsFractionRing A₀ F₀] [Algebra F₀ Ω] [IsScalarTower A₀ F₀ Ω] [IsIntegrallyClosed A₀]
    [IsNoetherianRing A₀] {n : ℕ} (h : ∀ b : R, ∃ P : A[X], P ≠ 0 ∧ P.natDegree ≤ n ∧ aeval b P = 0) :
    IsNoetherian A₀ (integralClosure A₀ R).toSubmodule := by
  haveI := (w826746 (F := F) (IsScalarTower.toAlgHom A R Ω).range (n := n) (by
    rintro _ ⟨b, rfl⟩
    exact (h b).imp fun P p => ⟨p.1, p.2.1, (aeval_algebraMap_apply Ω b P).trans (by rw [p.2.2, map_zero])⟩)).1
  obtain ⟨E, hE⟩ : ∃ E, E = adjoin F₀ (algebraMap R Ω '' integralClosure A₀ R) := ⟨_, rfl⟩
  haveI : FiniteDimensional F₀ E := hE ▸ (low cl (adjoin F ((IsScalarTower.toAlgHom A R Ω).range : Set Ω)) _ (by
    rintro _ ⟨b, hb, rfl⟩; exact ⟨subset_adjoin _ _ ⟨b, rfl⟩, IsIntegral.algebraMap hb⟩)).1
  haveI := IsIntegralClosure.isNoetherian A₀ F₀ E (integralClosure A₀ E)
  obtain ⟨j, hj⟩ : ∃ j : integralClosure A₀ R →ₐ[A₀] E, ∀ b, (j b).1 = algebraMap R Ω b :=
    ⟨((IsScalarTower.toAlgHom A₀ R Ω).comp (integralClosure A₀ R).val).codRestrict (E.toSubalgebra.restrictScalars A₀)
      fun b => hE.ge (subset_adjoin _ _ ⟨b, b.2, rfl⟩), fun _ => rfl⟩
  exact isNoetherian_of_injective (j.codRestrict (integralClosure A₀ E) fun b =>
    (Algebra.IsIntegral.isIntegral b).map j).toLinearMap fun a b c => Subtype.ext (FaithfulSMul.algebraMap_injective R Ω
      ((hj a).symm.trans ((congrArg (·.1.1) c).trans (hj b))))
end

attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {σ : Type}
theorem w131579 (K : Subring ℂ) (h : ∀ c : ℂ, IsIntegral K c → c ∈ K) (a : MvPolynomial σ ℂ) (i : IsIntegral (MvPolynomial σ K) a) :
    a ∈ Set.range (algebraMap (MvPolynomial σ K) (MvPolynomial σ ℂ)) :=
  MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun c hc => by
    obtain ⟨α, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, h _ (MvPolynomial.isIntegral_iff_isIntegral_coeff.1 i α)⟩, rfl⟩
theorem w072889 (c : ℂ) (h : IsIntegral w048350 c) : c ∈ w048350 := isIntegral_trans (A := integralClosure ℤ ℂ) c h
theorem w629325 {c : ℂ} : c ∈ v005914 ↔ IsAlgebraic ℚ c := mem_algebraicClosure_iff
instance : Algebra.IsAlgebraic ℤ v005914 := ⟨fun a => (isAlgebraic_algebraMap_iff (A := ℂ) Subtype.val_injective).1
  ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (w629325.1 a.2))⟩
theorem w699998 (c : ℂ) (h : IsIntegral v005914 c) : c ∈ v005914 :=
  w629325.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (h.isAlgebraic.restrictScalars ℤ))
theorem w563635 : w048350 ≤ v005914 := fun _ h => w629325.2 (IsIntegral.tower_top (A := ℚ) h).isAlgebraic
theorem v467982 {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {A B : MvPolynomial σ κ}
    (h : MvPolynomial.map (algebraMap κ Ω) A ∣ MvPolynomial.map (algebraMap κ Ω) B) : A ∣ B := by
  classical
  obtain ⟨r, hr⟩ := h
  obtain ⟨π, hπ⟩ := (Algebra.linearMap κ Ω).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap κ Ω).injective)
  refine ⟨∑ β ∈ r.support, MvPolynomial.monomial β (π (r.coeff β)), MvPolynomial.ext _ _ fun α => ?_⟩
  have e := congrArg (fun p => π (p.coeff α)) hr
  simp only [MvPolynomial.coeff_mul, MvPolynomial.coeff_map, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul] at e
  rw [MvPolynomial.coeff_mul]
  refine (LinearMap.congr_fun hπ _).symm.trans (e.trans (Finset.sum_congr rfl fun p _ => congrArg _ ?_))
  by_cases h : r.coeff p.2 = 0 <;> simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, h]
instance (K : Subring ℂ) : FaithfulSMul (MvPolynomial σ K) (MvPolynomial σ ℂ) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 (MvPolynomial.map_injective _ Subtype.val_injective)

variable {R : Type} [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : σ → R} {δ : σ → Derivation ℂ R R}
  {𝔇 : MvPolynomial σ ℂ} {d : ℕ}
local notation "𝔸" => MvPolynomial σ ℂ
theorem w095269 {T : Subalgebra ℂ R} {n : ℕ} (h : w879198 x T n) {b : R} (hb : b ∈ T) :
    ∃ P : Polynomial 𝔸, P ≠ 0 ∧ P.natDegree ≤ n ∧ P.eval₂ (MvPolynomial.aeval x : 𝔸 →ₐ[ℂ] R).toRingHom b = 0 := by
  obtain ⟨P, p0, p⟩ := h (fun i => b ^ i.1) fun i => pow_mem hb _
  refine ⟨∑ i, monomial i.1 (P i), fun z => p0 (funext fun i => ?_), natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.2), by simpa [eval₂_finset_sum] using p⟩
  simpa [coeff_monomial, Fin.val_inj] using congrArg (·.coeff i.1) z
theorem w370779 (h : w283858 V x δ 𝔇 d) (K : Subring ℂ) {P : Prop} (H : ∀ (Ω F F₀ : Type) [Field Ω] [IsAlgClosed Ω] [Field F] [Field F₀]
    [CharZero F] [CharZero F₀] [IsDomain R] [CharZero R] [Algebra 𝔸 R] [Algebra (MvPolynomial σ K) R]
    [IsScalarTower (MvPolynomial σ K) 𝔸 R] [Algebra R Ω] [Algebra 𝔸 Ω] [Algebra (MvPolynomial σ K) Ω] [IsScalarTower 𝔸 R Ω]
    [IsScalarTower (MvPolynomial σ K) R Ω] [IsScalarTower (MvPolynomial σ K) 𝔸 Ω] [Algebra 𝔸 F] [IsFractionRing 𝔸 F]
    [Algebra F Ω] [IsScalarTower 𝔸 F Ω] [Algebra (MvPolynomial σ K) F₀] [IsFractionRing (MvPolynomial σ K) F₀] [Algebra F₀ Ω]
    [IsScalarTower (MvPolynomial σ K) F₀ Ω] [FaithfulSMul R Ω] [FaithfulSMul 𝔸 R] [FaithfulSMul 𝔸 Ω] [Algebra.IsAlgebraic F Ω]
    [Algebra.IsIntegral 𝔸 R], algebraMap 𝔸 R = (MvPolynomial.aeval x : 𝔸 →ₐ[ℂ] R).toRingHom →
    algebraMap (MvPolynomial σ K) R = w399938 x K → P) : P := by
  haveI := h.dom.1
  haveI : CharZero R := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  obtain ⟨Ω, _, _, _, _, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra R Ω), FaithfulSMul R Ω ∧
      Algebra.IsAlgebraic R Ω := ⟨AlgebraicClosure (FractionRing R), _, inferInstance, inferInstance, .trans _ (FractionRing R) _,
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing R)).2 inferInstance⟩
  letI : Algebra 𝔸 R := (MvPolynomial.aeval x : 𝔸 →ₐ[ℂ] R).toRingHom.toAlgebra
  letI : Algebra (MvPolynomial σ K) R := (w399938 x K).toAlgebra
  letI : Algebra 𝔸 Ω := ((algebraMap R Ω).comp (algebraMap 𝔸 R)).toAlgebra
  letI : Algebra (MvPolynomial σ K) Ω := ((algebraMap R Ω).comp (w399938 x K)).toAlgebra
  haveI : IsScalarTower (MvPolynomial σ K) 𝔸 R := .of_algebraMap_eq' (w677281 x K)
  haveI : IsScalarTower 𝔸 R Ω := .of_algebraMap_eq' rfl
  haveI : IsScalarTower (MvPolynomial σ K) R Ω := .of_algebraMap_eq' rfl
  haveI : IsScalarTower (MvPolynomial σ K) 𝔸 Ω := .of_algebraMap_eq fun p => congrArg (algebraMap R Ω) (w489316 K p)
  haveI : FaithfulSMul 𝔸 R := (faithfulSMul_iff_algebraMap_injective _ _).2 (v255836 h)
  haveI : FaithfulSMul 𝔸 Ω := .trans _ R _
  haveI : FaithfulSMul (MvPolynomial σ K) Ω := .trans _ 𝔸 _
  haveI : Algebra.IsIntegral 𝔸 R := ⟨fun r => (h.dom.2 r).up⟩
  letI := FractionRing.liftAlgebra 𝔸 Ω
  letI := FractionRing.liftAlgebra (MvPolynomial σ K) Ω
  haveI := FractionRing.isScalarTower_liftAlgebra 𝔸 Ω
  haveI := FractionRing.isScalarTower_liftAlgebra (MvPolynomial σ K) Ω
  haveI : Algebra.IsAlgebraic (FractionRing 𝔸) Ω := (IsFractionRing.comap_isAlgebraic_iff (A := 𝔸)).1 (.trans _ R _)
  exact H Ω (FractionRing 𝔸) (FractionRing (MvPolynomial σ K)) rfl rfl

end w581521.w873567.A
