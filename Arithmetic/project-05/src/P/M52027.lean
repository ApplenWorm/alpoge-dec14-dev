module
public import P.M54019

@[expose] public section

noncomputable section
namespace w387988.w430892.w630122
open MvPolynomial

private theorem w602913 {k E ι : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
    (F' : IntermediateField k E) (v : ι → E) (w573381 : ∀ i, v i ∈ F') (g : MvPolynomial ι ℚ) :
    aeval v g ∈ F' := by
  induction g using MvPolynomial.induction_on with
  | C c => rw [aeval_C, eq_ratCast]; exact SubfieldClass.ratCast_mem F' c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (w573381 i)

private theorem w980806 {k E ι : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
    (F' : IntermediateField k E) (ψ : MvPolynomial ι ℚ →+* E) (w573381 : ∀ i, ψ (X i) ∈ F')
    (g : MvPolynomial ι ℚ) : ψ g ∈ F' := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    have h := eq_ratCast (ψ.comp MvPolynomial.C) c
    rw [RingHom.comp_apply] at h
    rw [h]; exact SubfieldClass.ratCast_mem F' c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (w573381 i)

private theorem w098110 {ι B : Type} [Field B]
    (f g : MvPolynomial ι ℚ →+* B) (h : ∀ i, f (X i) = g (X i)) (p : MvPolynomial ι ℚ) : f p = g p := by
  have hfg : f = g := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) h
    have h1 := eq_ratCast (f.comp MvPolynomial.C) c
    have h2 := eq_ratCast (g.comp MvPolynomial.C) c
    rw [RingHom.comp_apply] at h1 h2
    rw [h1, h2]
  rw [hfg]

theorem w064578 {k E C : Type} [Field k] [NumberField k] [Field E] [Field C] [CharZero C]
    [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C] [IsScalarTower k E C] {r : ℕ}
    (F : IntermediateField k E) [FiniteDimensional k F] (y : Fin (r + 1) → C) (hd : w499953 F y)
    {N : ℕ} (γ : Fin N → E) {K' : Type} [Field K'] [CharZero K'] (ι : K' →+* C)
    (hι : ∀ t : K', ∃ P Q : MvPolynomial (Fin (r + 1) ⊕ Fin N) ℚ,
      aeval (Sum.elim y fun j => algebraMap E C (γ j)) Q ≠ 0 ∧
        ι t * aeval (Sum.elim y fun j => algebraMap E C (γ j)) Q = aeval (Sum.elim y fun j => algebraMap E C (γ j)) P)
  :
    ∃ (F' : Type) (_ : Field F') (_ : NumberField F'), ∀ A : Subalgebra ℚ K', A.FG → Nonempty (A →ₐ[ℚ] F') := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let F' : IntermediateField k E := F ⊔ IntermediateField.adjoin k (Set.range γ)
  haveI : FiniteDimensional k (IntermediateField.adjoin k (Set.range γ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : FiniteDimensional k F' := IntermediateField.finiteDimensional_sup _ _
  haveI : CharZero F' := charZero_of_injective_algebraMap (algebraMap k F').injective
  haveI : FiniteDimensional ℚ F' := Module.Finite.trans k F'
  refine ⟨F', inferInstance, ⟨⟩, fun A hA => ?_⟩
  obtain ⟨s, rfl⟩ := hA
  choose P Q hQ hPQ using hι
  set z : Fin (r + 1) ⊕ Fin N → C := Sum.elim y fun j => algebraMap E C (γ j) with hz
  let sub : MvPolynomial (Fin (r + 1) ⊕ Fin N) ℚ →ₐ[ℚ] MvPolynomial (Fin (r + 1)) E :=
    aeval (Sum.elim X fun j => MvPolynomial.C (γ j))
  have w236198 : ∀ g, aeval y (sub g) = aeval z g := fun g =>
    w098110 ((aeval y).toRingHom.comp sub.toRingHom) (aeval z).toRingHom
      (fun i => by cases i <;> simp [sub, z]) g
  have w464301 : ∀ (x : Fin (r + 1) → E) g, eval x (sub g) = aeval (Sum.elim x γ) g := fun x g =>
    w098110 ((eval x).comp sub.toRingHom) (aeval (Sum.elim x γ)).toRingHom
      (fun i => by cases i <;> simp [sub]) g
  let q : MvPolynomial (Fin (r + 1)) E := ∏ t ∈ s, sub (Q t)
  have hq : aeval y q ≠ 0 := by
    simp only [q, map_prod, w236198]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => hQ t
  obtain ⟨x, hxF, w255491, hrel⟩ := hd q hq
  let L := Localization.Away q
  have hunit : ∀ t : (s : Set K'), IsUnit (algebraMap _ L (sub (Q t))) := fun t =>
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun t => sub (Q t)) (show (t : K') ∈ s from t.2)))
      (IsLocalization.Away.algebraMap_isUnit (S := L) q)
  let w : ↥(s : Set K') → L := fun t => algebraMap _ L (sub (P t)) * ↑(hunit t).unit⁻¹
  let w665873 : L →+* C := IsLocalization.Away.lift q (g := (aeval y).toRingHom) (isUnit_iff_ne_zero.mpr hq)
  let w464431 : L →+* E := IsLocalization.Away.lift q (g := eval x) (isUnit_iff_ne_zero.mpr w255491)
  have w850221 : ∀ a, w665873 (algebraMap _ L a) = aeval y a := fun a => IsLocalization.Away.lift_eq _ _ a
  have w836095 : ∀ a, w464431 (algebraMap _ L a) = eval x a := fun a => IsLocalization.Away.lift_eq _ _ a
  have w036682 : ∀ h : L, w665873 h = 0 → w464431 h = 0 := by
    intro h hh
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj q h
    have hY := congrArg w665873 ha
    have hX := congrArg w464431 ha
    rw [map_mul, hh, zero_mul, w850221] at hY
    rw [map_mul, map_pow, w836095, w836095, hrel a hY.symm] at hX
    exact (mul_eq_zero.mp hX).resolve_right (pow_ne_zero _ w255491)
  have hw : ∀ t, w665873 (w t) = ι t := fun t => by
    simp only [w, map_mul, map_units_inv, IsUnit.unit_spec, w850221, w236198]
    rw [← div_eq_mul_inv, div_eq_iff (hQ t)]
    exact (hPQ t).symm
  let θ : MvPolynomial (s : Set K') ℚ →+* L := eval₂Hom ((algebraMap (MvPolynomial (Fin (r + 1)) E) L).comp (algebraMap ℚ (MvPolynomial (Fin (r + 1)) E))) w
  let π : MvPolynomial (s : Set K') ℚ →ₐ[ℚ] Algebra.adjoin ℚ (s : Set K') :=
    aeval fun t => ⟨t, Algebra.subset_adjoin t.2⟩
  have w285844 : ∀ g, (π g : K') = aeval Subtype.val g := fun g =>
    w098110 ((Algebra.adjoin ℚ (s : Set K')).val.toRingHom.comp π.toRingHom)
      (aeval Subtype.val).toRingHom (fun i => by simp [π]) g
  have w094235 : Function.Surjective (π : MvPolynomial (s : Set K') ℚ →+* Algebra.adjoin ℚ (s : Set K')) := by
    intro a
    have hmem : (a : K') ∈ (aeval (R := ℚ) (Subtype.val : ↥(s : Set K') → K')).range := by
      rw [← Algebra.adjoin_eq_range]; exact a.2
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, Subtype.ext (by rw [AlgHom.coe_toRingHom, w285844]; exact hg)⟩
  let ψ : MvPolynomial (s : Set K') ℚ →+* E := w464431.comp θ
  have w441061 : RingHom.ker (π : MvPolynomial (s : Set K') ℚ →+* Algebra.adjoin ℚ (s : Set K')) ≤ RingHom.ker ψ := by
    intro g hg
    rw [RingHom.mem_ker] at hg ⊢
    have hg' : π g = 0 := hg
    have h0 : ι (aeval Subtype.val g) = 0 := by rw [← w285844, hg']; simp
    apply w036682
    rw [← h0]
    exact w098110 (w665873.comp θ) (ι.comp (aeval Subtype.val).toRingHom)
      (fun t => by simp [θ, hw]) g
  let ρ := (π : MvPolynomial (s : Set K') ℚ →+* Algebra.adjoin ℚ (s : Set K')).liftOfSurjective w094235 ⟨ψ, w441061⟩
  have hρ : ∀ a, ρ a ∈ F' := by
    intro a
    obtain ⟨g, rfl⟩ := w094235 a
    rw [RingHom.liftOfSurjective_comp_apply]
    refine w980806 F' ψ (fun t => ?_) g
    have hmem : ∀ g, eval x (sub g) ∈ F' := by
      intro g
      rw [w464301]
      refine w602913 F' _ (fun i => ?_) g
      cases i with
      | inl l => exact (le_sup_left : F ≤ F') (hxF l)
      | inr j =>
        have hj : γ j ∈ IntermediateField.adjoin k (Set.range γ) :=
          IntermediateField.subset_adjoin k _ (Set.mem_range_self j)
        exact (le_sup_right : IntermediateField.adjoin k (Set.range γ) ≤ F') hj
    simp only [ψ, θ, RingHom.comp_apply, eval₂Hom_X', w, map_mul, map_units_inv, IsUnit.unit_spec, w836095]
    exact mul_mem (hmem _) (inv_mem (hmem _))
  exact ⟨(ρ.codRestrict F' hρ).toRatAlgHom⟩

end w387988.w430892.w630122
