import P.M63615

set_option autoImplicit false

namespace w581521.v974137.T
open Polynomial

theorem w611321 {F κ R R' : Type*} [Field F] [Field κ] [Algebra F κ] [FiniteDimensional F κ]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra R F] [IsFractionRing R F] [Algebra R κ] [IsScalarTower R F κ]
    [CommRing R'] [IsDomain R'] [IsIntegrallyClosed R'] [Algebra R' F] [IsFractionRing R' F] [Algebra R' κ] [IsScalarTower R' F κ]
    {c : F} (hc : c ≠ 0) (h : ∀ i : ℕ, {a : R | algebraMap R F a * c ^ i ∈ (algebraMap R' F).range}.Finite) :
    {f : κ | IsIntegral R f ∧ IsIntegral R' (c • f)}.Finite := by
  classical
  refine (bUnion_roots_finite (algebraMap F κ) (Module.finrank F κ) ((Set.finite_le_nat (Module.finrank F κ)).biUnion
    fun i _ => (h i).image (algebraMap R F))).subset fun f ⟨h1, h2⟩ => ?_
  have hi : IsIntegral F f := h1.tower_top
  have hd := minpoly.natDegree_le (A := F) f
  simp only [Set.mem_iUnion]
  refine ⟨minpoly F f, ⟨hd, fun i => ⟨(minpoly F f).natDegree - i, (Nat.sub_le ..).trans hd, (minpoly R f).coeff i, ?_, ?_⟩⟩, ?_⟩
  · refine ⟨(minpoly R' (c • f)).coeff i, ?_⟩
    rw [← coeff_map, ← coeff_map, ← minpoly.isIntegrallyClosed_eq_field_fractions' F h1,
      ← minpoly.isIntegrallyClosed_eq_field_fractions' F h2, IsIntegrallyClosed.minpoly_smul hc hi, coeff_scaleRoots]
  · rw [← coeff_map, ← minpoly.isIntegrallyClosed_eq_field_fractions' F h1]
  · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (map_ne_zero (minpoly.ne_zero hi)), IsRoot, eval_map_algebraMap]
    exact minpoly.aeval F f

open Classical in
noncomputable def w207025 (k : Type*) [Field k] (σ : Type*) : Valuation (MvPolynomial σ k) NNReal where
  toFun a := if a = 0 then 0 else 2 ^ a.totalDegree
  map_zero' := if_pos rfl
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp [ha, hb, MvPolynomial.totalDegree_mul_of_isDomain ha hb, pow_add]
  map_add_le_max' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    by_cases h : a + b = 0
    · simp [h]
    simp only [ha, hb, h, if_false]
    rcases le_max_iff.mp (MvPolynomial.totalDegree_add a b) with l | l
    · exact le_max_of_le_left (pow_le_pow_right₀ one_le_two l)
    · exact le_max_of_le_right (pow_le_pow_right₀ one_le_two l)

theorem w773981 {k σ : Type*} [Field k] {a : MvPolynomial σ k} (h : a ≠ 0) : w207025 k σ a = 2 ^ a.totalDegree :=
  if_neg h

theorem w790290 (k σ : Type*) [Field k] : nonZeroDivisors (MvPolynomial σ k) ≤ (w207025 k σ).supp.primeCompl := by
  intro a ha
  rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff, w773981 (nonZeroDivisors.ne_zero ha)]
  positivity

theorem w134195 (R A F κ : Type*) [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Field F] [Field κ] [Algebra R A]
    [Algebra R F] [IsFractionRing R F] [Algebra A κ] [IsFractionRing A κ] [Algebra R κ] [Algebra F κ] [IsScalarTower R A κ]
    [IsScalarTower R F κ] [Module.Finite R A] [FaithfulSMul R A] : FiniteDimensional F κ :=
  Module.Finite.of_isLocalization R A (nonZeroDivisors R)

variable {k κ ι : Type*} [Field k] [Finite k] [Field κ] [Finite ι] (u : ι → κ)
theorem w171100 {s : ℕ} (F : Type*) [Field F] [Algebra (MvPolynomial (Fin s) k) F] [IsFractionRing (MvPolynomial (Fin s) k) F]
    [Algebra F κ] [FiniteDimensional F κ] [Algebra (MvPolynomial (Fin s) k) κ] [IsScalarTower (MvPolynomial (Fin s) k) F κ]
    (hu : ∀ j, IsIntegral (MvPolynomial (Fin s) k) (u j)) :
    {f : κ | ∀ O : ValuationSubring κ, ∃ j, ∃ a ∈ O, f = a * u j}.Finite := by
  classical
  set R := MvPolynomial (Fin s) k
  set w := (w207025 k (Fin s)).extendToLocalization (w790290 k _) F
  set O := w.valuationSubring
  haveI : Algebra.IsAlgebraic O κ := (IsFractionRing.comap_isAlgebraic_iff (A := O) (K := F)).mpr inferInstance
  obtain ⟨c, c0, hc⟩ := Algebra.IsAlgebraic.exists_integral_multiples O (Set.finite_range u).toFinset
  have c1 : (c : F) ≠ 0 := fun h => c0 (Subtype.ext h)
  refine (w611321 (R := R) (R' := O) c1 fun i => ?_).subset fun f hf => ⟨w566315 fun V hV => ?_, w566315 fun V hV => ?_⟩
  · obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (w (c ^ i : F))⁻¹ (one_lt_two (α := NNReal))
    haveI : Finite (MvPolynomial.restrictTotalDegree (Fin s) k m) := Module.finite_of_finite k
    refine (Set.toFinite (MvPolynomial.restrictTotalDegree (Fin s) k m : Set R)).subset fun a ⟨b, hb⟩ => ?_
    by_cases ha : a = 0
    · simp [ha]
    have l : w (algebraMap R F a * c ^ i) ≤ 1 := hb ▸ b.2
    rw [map_mul, Valuation.extendToLocalization_apply_map_apply, mul_comm,
      ← le_inv_mul_iff₀ (w.pos_iff.mpr (pow_ne_zero _ c1)), mul_one, w773981 ha] at l
    exact (MvPolynomial.mem_restrictTotalDegree ..).mpr ((pow_lt_pow_iff_right₀ one_lt_two).mp (l.trans_lt hm)).le
  · obtain ⟨j, a, ha, rfl⟩ := hf V
    exact mul_mem ha (w090660 (hu j) V hV)
  · obtain ⟨j, a, ha, rfl⟩ := hf V
    rw [← mul_smul_comm]
    exact mul_mem ha (w090660 (hc _ (by simp)) V hV)

variable (A : Type*) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [Algebra A κ] [IsFractionRing A κ]
  (hu : ∀ j, IsIntegral A (u j))
include k hu
theorem w721766 : {f : κ | ∀ O : ValuationSubring κ, ∃ j, ∃ a ∈ O, f = a * u j}.Finite := by
  obtain ⟨s, g, inj, fin⟩ := exists_finite_inj_algHom_of_fg k A
  letI := g.toRingHom.toAlgebra
  haveI : Module.Finite (MvPolynomial (Fin s) k) A := fin
  letI : Algebra (MvPolynomial (Fin s) k) κ := ((algebraMap A κ).comp g.toRingHom).toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin s) k) A κ := .of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul (MvPolynomial (Fin s) k) A := (faithfulSMul_iff_algebraMap_injective ..).mpr inj
  haveI : FaithfulSMul (MvPolynomial (Fin s) k) κ :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr ((IsFractionRing.injective A κ).comp inj)
  letI := FractionRing.liftAlgebra (MvPolynomial (Fin s) k) κ
  haveI := w134195 (MvPolynomial (Fin s) k) A (FractionRing (MvPolynomial (Fin s) k)) κ
  exact w171100 u (k := k) (s := s) (FractionRing (MvPolynomial (Fin s) k)) fun j => isIntegral_trans _ (hu j)

theorem w569164 (χ : κ ≃+* κ) {h : κ} (h0 : h ≠ 0) (hi : ∀ (O : ValuationSubring κ) j, ∃ i, ∃ a ∈ O, h * u j = a * χ (u i)) :
    ∃ m : ℕ, 0 < m ∧ ∃ c, ∀ j, χ^[m] (u j) = c * u j := by
  have fin := w721766 (k := k) u A hu
  set W := {f : κ | ∀ O : ValuationSubring κ, ∃ j, ∃ a ∈ O, f = a * u j}
  have mp : Set.MapsTo (fun f => χ.symm (h * f)) W W := fun f hf O => by
    obtain ⟨j, a, ha, rfl⟩ := hf (O.comap χ.symm.toRingHom)
    obtain ⟨i, b, hb, e⟩ := hi (O.comap χ.symm.toRingHom) j
    exact ⟨i, χ.symm (a * b), mul_mem ha hb, by simp only [mul_left_comm h, e, ← mul_assoc, map_mul, χ.symm_apply_apply]⟩
  haveI := fin.to_subtype
  have w723868 : Function.Bijective (mp.restrict _ W W) := Finite.injective_iff_bijective.mp fun a b e =>
    Subtype.ext (mul_left_cancel₀ h0 (χ.symm.injective (congrArg Subtype.val e)))
  obtain ⟨m, m0, hm⟩ := (isOfFinOrder_of_finite (G := Equiv.Perm W) (Equiv.ofBijective _ w723868)).exists_pow_eq_one
  have it : ∀ m : ℕ, ∃ c, ∀ f : W, χ^[m] (((Equiv.ofBijective _ w723868 : Equiv.Perm W) ^ m) f) = c * f := fun m => by
    induction m with
    | zero => exact ⟨1, by simp⟩
    | succ m ih =>
      obtain ⟨c, e⟩ := ih
      refine ⟨χ c * h, fun f => ?_⟩
      rw [Function.iterate_succ_apply', pow_succ, Equiv.Perm.mul_apply, e, map_mul, mul_assoc]
      exact congrArg _ (χ.apply_symm_apply _)
  obtain ⟨c, e⟩ := it m
  exact ⟨m, m0, c, fun j => by simpa [hm] using e ⟨u j, fun O => ⟨j, 1, one_mem _, (one_mul _).symm⟩⟩⟩

end w581521.v974137.T
