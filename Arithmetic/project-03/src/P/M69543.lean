module
public import P.M09743

@[expose] public section

noncomputable section

namespace w439130.w611278.w681870.w398652

open NumberField IsDedekindDomain TensorProduct

namespace w637351

variable {L K L' K' : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field L'] [NumberField L']
  [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L L']

abbrev w436563 : Algebra (𝓞 L) K' := ((algebraMap K K').comp (algebraMap (𝓞 L) K)).toAlgebra

end w637351

open w637351 in
public theorem w174969 : w637351 := by
  intro L K L' K' _ _ _ _ _ _ _ _ _ _ w w' O w875129 w386174 w448920 hc hw
  letI : Algebra (𝓞 L) K' := w436563 (L := L) (K := K) (K' := K')
  haveI : Algebra.FormallySmooth (𝓞 L) O := w875129
  haveI : Algebra.EssFiniteType (𝓞 L) O := w386174
  haveI : IsScalarTower (𝓞 L) K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (𝓞 L) (𝓞 L') K' := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap K K' (algebraMap (𝓞 L) K x) = algebraMap (𝓞 L') K' (algebraMap (𝓞 L) (𝓞 L') x)
    rw [IsScalarTower.algebraMap_apply (𝓞 L) L K, IsScalarTower.algebraMap_apply (𝓞 L') L' K']
    exact (RingHom.congr_fun hc.1 _).trans (congrArg (algebraMap L' K') (by
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]))
  let g : O →ₐ[𝓞 L] K' := (IsScalarTower.toAlgHom (𝓞 L) K K').comp O.val
  let Θ : 𝓞 L' ⊗[𝓞 L] O →ₐ[𝓞 L'] K' :=
    Algebra.TensorProduct.lift (Algebra.ofId (𝓞 L') K') g fun _ _ => Commute.all _ _
  have hΘ : ∀ (a : 𝓞 L') (o : O), Θ (a ⊗ₜ o) = algebraMap (𝓞 L') K' a * algebraMap K K' o := by
    intro a o
    rfl
  have hrange : Θ.range = Algebra.adjoin (𝓞 L') (algebraMap K K' '' (O : Set K)) := by
    apply le_antisymm
    · intro y hy
      obtain ⟨z, rfl⟩ := (AlgHom.mem_range Θ).mp hy
      clear hy
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a o =>
        rw [hΘ]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) (Algebra.subset_adjoin ⟨o, o.2, rfl⟩)
      | add x y hx hy =>
        rw [map_add]
        exact Subalgebra.add_mem _ hx hy
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨o, ho, rfl⟩
      exact (AlgHom.mem_range Θ).mpr ⟨1 ⊗ₜ ⟨o, ho⟩, by rw [hΘ, map_one, one_mul]⟩
  have hinj : Function.Injective Θ := by
    classical
    haveI : FaithfulSMul (𝓞 L) K := (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
      rw [IsScalarTower.algebraMap_eq (𝓞 L) L K]
      exact (algebraMap L K).injective.comp (IsFractionRing.injective _ _))
    haveI : FaithfulSMul (𝓞 L) (𝓞 L') := (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
      intro a b h
      apply IsFractionRing.injective (𝓞 L) L
      apply (algebraMap L L').injective
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply (𝓞 L) (𝓞 L') L', IsScalarTower.algebraMap_apply (𝓞 L) (𝓞 L') L', h])
    haveI : Module.Flat (𝓞 L) O := inferInstance
    haveI : Module.Flat (𝓞 L) (𝓞 L') := inferInstance
    have hli : ∀ (n : ℕ) (x : Fin n → K), LinearIndependent L x → ∀ a : Fin n → L',
        ∑ i, algebraMap L' K' (a i) * algebraMap K K' (x i) = 0 → ∀ i, a i = 0 := by
      have w203463 : (algebraMap L K).toAlgebra = (inferInstance : Algebra L K) :=
        Algebra.algebra_ext _ _ fun _ => rfl
      have w970366 : (algebraMap L' K').toAlgebra = (inferInstance : Algebra L' K') :=
        Algebra.algebra_ext _ _ fun _ => rfl
      have hdis : ∀ (n : ℕ) (x : Fin n → K), LinearIndependent L x →
          LinearIndependent L' (algebraMap K K' ∘ x) := by
        have h := hc.2.1
        rw [w203463, w970366] at h
        exact h
      intro n x hx a ha
      have h1 := hdis n x hx
      rw [Fintype.linearIndependent_iff] at h1
      exact h1 a (by simpa only [Algebra.smul_def, Function.comp_apply] using ha)
    rw [injective_iff_map_eq_zero Θ]
    intro z hz
    obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
    let V : S → K := fun p => ((p : 𝓞 L' × O).2 : K)
    obtain ⟨t, w082701, w814996, w836445⟩ := exists_linearIndependent L (Set.range V)
    haveI : Fintype t := ((Set.finite_range V).subset w082701).fintype
    have w686547 : ∀ u : t, (u : K) ∈ O := fun u => by
      obtain ⟨p, hp⟩ := w082701 u.2
      rw [← hp]
      exact (p : 𝓞 L' × O).2.2
    let ou : t → O := fun u => ⟨u, w686547 u⟩
    have w639332 : ∀ p : S, ∃ c : t → L, ∑ u, c u • (u : K) = V p := fun p => by
      have hp : V p ∈ Submodule.span L (Set.range fun u : t => (u : K)) := by
        rw [Subtype.range_coe, w814996]
        exact Submodule.subset_span ⟨p, rfl⟩
      exact (Submodule.mem_span_range_iff_exists_fun L).mp hp
    choose c hc' using w639332
    obtain ⟨⟨s0, hs0⟩, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 L))
      (fun pu : S × t => c pu.1 pu.2)
    choose d hd using hs
    have hrel : ∀ p : S, s0 • (p : 𝓞 L' × O).2 = ∑ u, d (p, u) • ou u := fun p => by
      apply Subtype.ext
      simp only [Subalgebra.coe_smul, SetLike.val_smul, AddSubmonoidClass.coe_finset_sum, ou]
      change s0 • V p = _
      rw [← hc' p, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← algebraMap_smul L (d (p, u)) (u : K), hd (p, u)]
      simp only [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply (𝓞 L) L K]
      ring
    let a' : t → 𝓞 L' := fun u => ∑ p : S, d (p, u) • (p : 𝓞 L' × O).1
    have w240261 : s0 • (∑ i ∈ S, i.1 ⊗ₜ[𝓞 L] i.2) = ∑ u, a' u ⊗ₜ[𝓞 L] ou u := by
      rw [Finset.smul_sum, ← Finset.sum_coe_sort S]
      have hp : ∀ p : S, s0 • ((p : 𝓞 L' × O).1 ⊗ₜ[𝓞 L] (p : 𝓞 L' × O).2) =
          ∑ u, (d (p, u) • (p : 𝓞 L' × O).1) ⊗ₜ[𝓞 L] ou u := fun p => by
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, hrel p, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [TensorProduct.smul_tmul]
      rw [Finset.sum_congr rfl fun p _ => hp p, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← TensorProduct.sum_tmul]
    have w876940 : Θ (∑ u, a' u ⊗ₜ[𝓞 L] ou u) = 0 := by
      rw [← w240261, Algebra.smul_def, map_mul, hz, mul_zero]
    rw [map_sum] at w876940
    simp only [hΘ] at w876940
    let en := Fintype.equivFin t
    have ha0 : ∀ u, a' u = 0 := by
      have hx : LinearIndependent L (fun i => ((en.symm i : t) : K)) := w836445.comp _ en.symm.injective
      have h := hli _ _ hx (fun i => (a' (en.symm i) : L')) (by
        rw [← w876940, ← en.symm.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K'])
      intro u
      have := h (en u)
      simp only [Equiv.symm_apply_apply] at this
      exact_mod_cast this
    have w579418 : s0 • (∑ i ∈ S, i.1 ⊗ₜ[𝓞 L] i.2) = 0 := by
      rw [w240261]
      simp [ha0]
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := 𝓞 L' ⊗[𝓞 L] O) hs0
    exact hreg (w579418.trans (smul_zero s0).symm)
  let e : 𝓞 L' ⊗[𝓞 L] O ≃ₐ[𝓞 L'] Algebra.adjoin (𝓞 L') (algebraMap K K' '' (O : Set K)) :=
    (AlgEquiv.ofInjective Θ hinj).trans (Subalgebra.equivOfEq _ _ hrange)
  refine ⟨Algebra.FormallySmooth.of_equiv e, (Algebra.EssFiniteType.iff_of_algEquiv e).mp inferInstance, ?_⟩
  classical
  obtain ⟨π, hπ'⟩ := w.valuation_exists_uniformizer' L
  have hπ : w.valuation L (algebraMap (𝓞 L) L π) = WithZero.exp (-1) := hπ'
  have w452736 : (algebraMap (𝓞 L) L π) ≠ 0 := fun h => by
    rw [h, map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  have w322930 : ∀ c ∈ w.asIdeal, algebraMap (𝓞 L) O c ∈ Ideal.span {algebraMap (𝓞 L) O π} := by
    intro c hc
    by_cases hc0 : c = 0
    · rw [hc0, map_zero]
      exact Ideal.zero_mem _
    have w144612 : w.valuation L (algebraMap (𝓞 L) L c) < 1 :=
      (w.valuation_lt_one_iff_mem (K := L) c).mpr hc
    have w986022 : w.valuation L (algebraMap (𝓞 L) L c) ≠ 0 := by
      rw [Ne, map_eq_zero]
      exact fun h => hc0 (IsFractionRing.injective (𝓞 L) L (h.trans (map_zero _).symm))
    have hle : w.valuation L (algebraMap (𝓞 L) L c) ≤ WithZero.exp (-1) := by
      rw [← WithZero.exp_log w986022, WithZero.exp_le_exp]
      rw [← WithZero.exp_log w986022, WithZero.exp_lt_one_iff] at w144612
      omega
    have hq : algebraMap L K (algebraMap (𝓞 L) L c / algebraMap (𝓞 L) L π) ∈ O := by
      rw [w448920, map_div₀, hπ, div_le_one₀ (zero_lt_iff.mpr WithZero.exp_ne_zero)]
      exact hle
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨_, hq⟩, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply (𝓞 L) L K]
    rw [map_div₀, div_mul_cancel₀ _ ((map_ne_zero _).mpr w452736)]
  have w477261 : Ideal.span {algebraMap (𝓞 L) O π} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have w275887 : (y : K) = algebraMap L K (algebraMap (𝓞 L) L π)⁻¹ := by
      have h := congrArg (Subtype.val : O → K) hy
      simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_one,
        IsScalarTower.algebraMap_apply (𝓞 L) L K] at h
      rw [map_inv₀]
      exact eq_inv_of_mul_eq_one_right h
    have w598112 : algebraMap L K (algebraMap (𝓞 L) L π)⁻¹ ∈ O := w275887 ▸ y.2
    have hmem := (w448920 _).mp w598112
    rw [map_inv₀, hπ, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_zero, WithZero.exp_le_exp] at hmem
    omega
  obtain ⟨n, hn, w292968⟩ := Ideal.exists_le_maximal _ w477261
  letI : Field (O ⧸ n) := Ideal.Quotient.field n
  let Ω := AlgebraicClosure (O ⧸ n)
  let w399631 : O →+* Ω := (algebraMap (O ⧸ n) Ω).comp (Ideal.Quotient.mk n)
  have w264240 : ∀ c ∈ w.asIdeal, w399631 (algebraMap (𝓞 L) O c) = 0 := fun c hc => by
    change algebraMap (O ⧸ n) Ω (Ideal.Quotient.mk n _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (w292968 (w322930 c hc)), map_zero]
  haveI : w.asIdeal.IsMaximal := w.isMaximal
  haveI : w'.asIdeal.IsMaximal := w'.isMaximal
  letI : Field (𝓞 L ⧸ w.asIdeal) := Ideal.Quotient.field _
  letI : Field (𝓞 L' ⧸ w'.asIdeal) := Ideal.Quotient.field _
  have hQ : w.asIdeal ≤ w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 L')) := fun c hc => by
    rw [Ideal.mem_comap]
    apply (w'.valuation_lt_one_iff_mem (K := L') _).mp
    have h1 : algebraMap (𝓞 L') L' (algebraMap (𝓞 L) (𝓞 L') c) = algebraMap L L' (algebraMap (𝓞 L) L c) := by
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    change w'.valuation L' (algebraMap (𝓞 L') L' (algebraMap (𝓞 L) (𝓞 L') c)) < 1
    rw [h1, hw]
    exact (w.valuation_lt_one_iff_mem (K := L) c).mpr hc
  letI : Algebra (𝓞 L ⧸ w.asIdeal) (𝓞 L' ⧸ w'.asIdeal) := Ideal.Quotient.algebraQuotientOfLEComap hQ
  let j : 𝓞 L ⧸ w.asIdeal →+* Ω := Ideal.Quotient.lift w.asIdeal (w399631.comp (algebraMap (𝓞 L) O)) w264240
  letI : Algebra (𝓞 L ⧸ w.asIdeal) Ω := j.toAlgebra
  haveI : Finite (𝓞 L' ⧸ w'.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w'.asIdeal w'.ne_bot
  haveI : Module.Finite (𝓞 L ⧸ w.asIdeal) (𝓞 L' ⧸ w'.asIdeal) := Module.Finite.of_finite
  let w842246 : 𝓞 L' ⧸ w'.asIdeal →ₐ[𝓞 L ⧸ w.asIdeal] Ω := IsAlgClosed.lift
  let w674330 : 𝓞 L' →+* Ω := w842246.toRingHom.comp (Ideal.Quotient.mk w'.asIdeal)
  have w119278 : ∀ x : 𝓞 L, w674330 (algebraMap (𝓞 L) (𝓞 L') x) = w399631 (algebraMap (𝓞 L) O x) := fun x => by
    change w842246 (Ideal.Quotient.mk w'.asIdeal (algebraMap (𝓞 L) (𝓞 L') x)) = _
    have w062960 : Ideal.Quotient.mk w'.asIdeal (algebraMap (𝓞 L) (𝓞 L') x) =
        algebraMap (𝓞 L ⧸ w.asIdeal) (𝓞 L' ⧸ w'.asIdeal) (Ideal.Quotient.mk w.asIdeal x) := rfl
    rw [w062960, AlgHom.commutes]
    rfl
  letI : Algebra (𝓞 L) Ω := (w399631.comp (algebraMap (𝓞 L) O)).toAlgebra
  let f1 : 𝓞 L' →ₐ[𝓞 L] Ω := { w674330 with commutes' := w119278 }
  let g1 : O →ₐ[𝓞 L] Ω := { w399631 with commutes' := fun _ => rfl }
  let ρ : 𝓞 L' ⊗[𝓞 L] O →ₐ[𝓞 L] Ω := Algebra.TensorProduct.lift f1 g1 fun _ _ => Commute.all _ _
  let χ : Algebra.adjoin (𝓞 L') (algebraMap K K' '' (O : Set K)) →+* Ω :=
    ρ.toRingHom.comp e.symm.toRingHom
  intro htop
  have hle : w'.asIdeal.map (algebraMap (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' (O : Set K))))
      ≤ RingHom.ker χ := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change ρ (e.symm (algebraMap _ _ r)) = 0
    rw [AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.lift_tmul]
    change w842246 (Ideal.Quotient.mk w'.asIdeal (algebraMap (𝓞 L') (𝓞 L') r)) * g1 1 = 0
    rw [Algebra.algebraMap_self, RingHom.id_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero, zero_mul]
  rw [htop] at hle
  exact RingHom.ker_ne_top χ (top_le_iff.mp hle)


end w439130.w611278.w681870.w398652
