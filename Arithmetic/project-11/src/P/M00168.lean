import P.M20549
import P.M08153

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module w439130.D
open scoped IntermediateField.algebraAdjoinAdjoin

section w857389
variable {R : Type*} [CommRing R]

private def w690593 : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private def w459703 : MvPolynomial (Fin 2) R ≃+* R[X][X] :=
  RingEquiv.ofRingHom (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp C) ![C X, X]) w690593
    (by
      refine ringHom_ext' (ringHom_ext (fun a => ?_) ?_) ?_ <;> simp [w690593])
    (by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp [w690593]
      · fin_cases i <;> simp [w690593])

private theorem w603040 (G : MvPolynomial (Fin 2) R) : w459703 G = w691968 G := rfl

end w857389

variable {Ω : Type} [Field Ω] [Algebra w340002 Ω]

private theorem w872593 (x y : Ω) (G : MvPolynomial (Fin 2) w340002) :
    (w691968 G).eval₂ (aeval x).toRingHom y = MvPolynomial.aeval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [w691968]
  | add p q hp hq => simp_all [w691968]
  | mul_X p i hp => fin_cases i <;> simp_all [w691968]

private theorem w180545 (F : MvPolynomial (Fin 2) w340002) (x y : Ω) (hx : Transcendental w340002 x)
    (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    IsIntegral w340002⟮x⟯ y ∧ finrank w340002⟮x⟯ w340002⟮x⟯⟮y⟯ = (w691968 F).natDegree := by
  have : UniqueFactorizationMonoid (Algebra.adjoin w340002 {x}) := hx.uniqueFactorizationMonoid_adjoin
  let e := algEquivOfTranscendental w340002 x hx
  let φ := (w691968 F).map (e : w340002[X] →+* Algebra.adjoin w340002 {x})
  have w349505 : Irreducible φ := by
    rw [show φ = mapEquiv e.toRingEquiv (w691968 F) from rfl, MulEquiv.irreducible_iff,
      ← w603040, MulEquiv.irreducible_iff]
    exact hirr
  have w992415 : φ.natDegree = (w691968 F).natDegree := natDegree_map_eq_of_injective e.injective _
  have hF' := hF
  rw [← w872593] at hF'
  have w795580 : (w691968 F).natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at hF'
    have hc : (w691968 F).coeff 0 = 0 := transcendental_iff_injective.1 hx (by simpa using hF')
    apply hirr.ne_zero
    apply w459703.injective
    rw [w603040, map_zero, eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have hprim : φ.IsPrimitive := w349505.isPrimitive (by rwa [w992415])
  let ψ := φ.map (algebraMap (Algebra.adjoin w340002 {x}) w340002⟮x⟯)
  have w373783 : Irreducible ψ := (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := w340002⟮x⟯)).1 w349505
  have w117169 : ψ.natDegree = (w691968 F).natDegree := by
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ w340002⟮x⟯), w992415]
  have hcomp : ((algebraMap w340002⟮x⟯ Ω).comp (algebraMap (Algebra.adjoin w340002 {x}) w340002⟮x⟯)).comp
      (e : w340002[X] →+* Algebra.adjoin w340002 {x}) = (aeval x).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [e]
  have w432456 : aeval y ψ = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    exact hF'
  have hint : IsIntegral w340002⟮x⟯ y := (show IsAlgebraic w340002⟮x⟯ y from
      ⟨ψ, w373783.ne_zero, w432456⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible w373783 w432456,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 w373783.ne_zero)), w117169]

theorem w973904 (F : MvPolynomial (Fin 2) w340002) (x y : Ω) (e : w340002) (hx : Transcendental w340002 x)
    (hgen : w340002⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    ∃ C : w569116 Ω, C.t = (x - algebraMap w340002 Ω e)⁻¹ ∧ C.v838020 = (w691968 F).natDegree := by
  set t := (x - algebraMap w340002 Ω e)⁻¹
  have hxt : x = t⁻¹ + algebraMap w340002 Ω e := by simp [t]
  have heq : w340002⟮t⟯ = w340002⟮x⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · exact inv_mem (sub_mem (mem_adjoin_simple_self w340002 x) (IntermediateField.algebraMap_mem _ e))
    · rw [hxt]
      exact add_mem (inv_mem (mem_adjoin_simple_self w340002 t)) (IntermediateField.algebraMap_mem _ e)
  have w592256 : Transcendental w340002 t := fun h => hx
      (by rw [hxt]; exact h.inv.add (isAlgebraic_algebraMap e))
  obtain ⟨hint, w795580⟩ := w180545 F x y hx hF hirr
  have htop : w340002⟮x⟯⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := w340002), adjoin_simple_adjoin_simple, hgen]
  have w896599 : FiniteDimensional w340002⟮x⟯ Ω := by
    have := adjoin.finiteDimensional hint
    rw [htop] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  have w967538 : finrank w340002⟮x⟯ Ω = (w691968 F).natDegree := by rw [← finrank_top', ← htop, w795580]
  have hfin : FiniteDimensional w340002⟮t⟯ Ω := by rw [heq]; exact w896599
  have hrank : finrank w340002⟮t⟯ Ω = (w691968 F).natDegree := by rw [heq]; exact w967538
  have : w563048.V.w523590 w340002 Ω := ⟨⟨t, w592256, hfin⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap w340002 Ω).injective
  have hsep : w403962.v882245.w903725 w340002 t := ⟨w592256, inferInstance⟩
  exact ⟨⟨t, w592256, hfin, w403962.v882245.w093574 w340002 t, w403962.v882245.w853243 hsep⟩,
      rfl, hrank⟩

theorem w055421 (x y a : Ω) (e : w340002) (hgen : w340002⟮x, y⟯ = ⊤) (ha : a ≠ 0)
    (hax : a ∈ w340002⟮x⟯) :
    w340002⟮(x - algebraMap w340002 Ω e)⁻¹, a * y⟯ = ⊤ := by
  set L := w340002⟮(x - algebraMap w340002 Ω e)⁻¹, a * y⟯
  have ht : (x - algebraMap w340002 Ω e)⁻¹ ∈ L := subset_adjoin _ _ (by simp)
  have hay : a * y ∈ L := subset_adjoin _ _ (by simp)
  have hxL : x ∈ L := by simpa using add_mem (inv_mem ht) (IntermediateField.algebraMap_mem L e)
  have w073567 : a ∈ L := adjoin_simple_le_iff.2 hxL hax
  have hyL : y ∈ L := by
    have := mul_mem (inv_mem w073567) hay
    rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at this
  rw [eq_top_iff, ← hgen, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxL, hyL⟩

theorem w672083 (C : w569116 Ω) (p : w340002[X][X]) (hp : p.Monic) (y₁ : Ω)
    (h : p.eval₂ (aeval C.t).toRingHom y₁ = 0) (w795580 : p.natDegree = C.v838020)
    (hgen : w340002⟮C.t, y₁⟯ = ⊤) :
    (p.map (aeval C.t).toRingHom).Separable := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap w340002 Ω).injective
  let f : w340002[X] →+* w340002⟮C.t⟯ := (aeval (AdjoinSimple.gen w340002 C.t)).toRingHom
  have hf : (algebraMap w340002⟮C.t⟯ Ω).comp f = (aeval C.t).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [f]
  have hq : (p.map f).Monic := hp.map f
  have w432456 : aeval y₁ (p.map f) = 0 := by
    rw [aeval_def, eval₂_map, hf]
    exact h
  have hint : IsIntegral w340002⟮C.t⟯ y₁ := ⟨p.map f, hq, w432456⟩
  have htop : w340002⟮C.t⟯⟮y₁⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := w340002), adjoin_simple_adjoin_simple, hgen]
  have w577688 : (p.map f).natDegree = (minpoly w340002⟮C.t⟯ y₁).natDegree := by
    rw [hp.natDegree_map f, w795580, w569116.v838020, ← adjoin.finrank hint, htop, finrank_top']
  have w159613 : p.map f = minpoly w340002⟮C.t⟯ y₁ :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hq (minpoly.dvd _ _ w432456) w577688.le
  rw [← hf, ← Polynomial.map_map, w159613]
  exact (minpoly.irreducible hint).separable.map

end w403962.w578840
