module

public import P.M86713

@[expose] public section

noncomputable section
namespace w439130.V.w121505

open IsLocalRing

private theorem w228840 {K : Type*} [Field K] [IsAlgClosed K] (a : Kˣ) {n : ℤ}
    (hn : n ≠ 0) : ∃ b : Kˣ, b ^ n = a := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) (Int.natAbs_pos.mpr hn)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact a.ne_zero (by rw [← hc, zero_pow (Int.natAbs_pos.mpr hn).ne'])
  have hu : Units.mk0 c hc0 ^ n.natAbs = a := Units.ext (by simp [hc])
  rcases Int.natAbs_eq n with h | h
  · exact ⟨Units.mk0 c hc0, by rw [h, zpow_natCast, hu]⟩
  · exact ⟨(Units.mk0 c hc0)⁻¹, by rw [h, zpow_neg, inv_zpow, inv_inv, zpow_natCast, hu]⟩

@[instance_reducible]
private noncomputable def w203626 (K : Type*) [Field K] [IsAlgClosed K] :
    DivisibleBy (Additive Kˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun hn a => by
    obtain ⟨b, hb⟩ := w228840 (Additive.toMul a) hn
    exact ⟨Additive.ofMul b, by simp only; rw [← ofMul_zpow, hb, ofMul_toMul]⟩

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω)

private abbrev w298074 : Type := AlgebraicClosure (ResidueField O)

private def w728921 : O →+* w298074 O :=
  (algebraMap (ResidueField O) (w298074 O)).comp (residue O)

private def w729537 : Oˣ →* Ωˣ := Units.map O.subtype.toMonoidHom

private theorem w073730 :
    ∃ s : Ωˣ →* (w298074 O)ˣ, ∀ x : Oˣ,
      s (w729537 O x) = Units.map (w728921 O).toMonoidHom x := by
  have := w203626 (w298074 O)
  have hinj : Function.Injective (MonoidHom.toAdditive (w729537 O)) := by
    intro x y h
    have h' : (((w729537 O (Additive.toMul x) : Ωˣ) : Ω)) =
        ((w729537 O (Additive.toMul y) : Ωˣ) : Ω) :=
      congrArg (fun z : Additive Ωˣ => ((Additive.toMul z : Ωˣ) : Ω)) h
    exact Additive.toMul.injective (Units.ext (Subtype.ext h'))
  have w284363 := Module.Baer.of_divisible (Additive (w298074 O)ˣ)
  obtain ⟨s, hs⟩ := w284363.extension_property_addMonoidHom _ hinj
    (MonoidHom.toAdditive (Units.map (w728921 O).toMonoidHom))
  exact ⟨MonoidHom.toAdditive.symm s, fun x => DFunLike.congr_fun hs (Additive.ofMul x)⟩

private abbrev w549858 : Type := MonoidAlgebra (w298074 O) O.ValueGroupˣ

private def w674900 : Ωˣ →* O.ValueGroupˣ :=
  Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom

private def w217738 (s : Ωˣ →* (w298074 O)ˣ) : Ωˣ →* w549858 O where
  toFun x := MonoidAlgebra.single (w674900 O x) (s x : w298074 O)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' x y := by simp [MonoidAlgebra.single_mul_single]

open scoped Classical in
private def w868721 (s : Ωˣ →* (w298074 O)ˣ) : Ω →*₀ w549858 O where
  toFun y := if h : y = 0 then 0 else w217738 O s (Units.mk0 y h)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [mul_ne_zero hx hy, hx, hy, dite_false, ← map_mul]
    exact congrArg _ (Units.ext rfl)

private theorem w295807 (s : Ωˣ →* (w298074 O)ˣ) {u : Ω} (hu : u ≠ 0) :
    w868721 O s u = w217738 O s (Units.mk0 u hu) := by
  simp [w868721, hu]

private theorem w320208 {u : Ωˣ} (hu : O.valuation (u : Ω) = 1) :
    ∃ x : Oˣ, w729537 O x = u :=
  ⟨O.unitGroupMulEquiv ⟨u, hu⟩, Units.ext rfl⟩

private theorem w465679 (x : Oˣ) :
    w728921 O (x : O) = 1 ↔ O.valuation (((x : O) : Ω) - 1) < 1 := by
  have key : w728921 O (x : O) = 1 ↔ residue O (x : O) = 1 := by
    rw [w728921, RingHom.comp_apply, ← map_one (algebraMap (ResidueField O) _)]
    exact (algebraMap (ResidueField O) (w298074 O)).injective.eq_iff
  rw [key, ← sub_eq_zero, ← map_one (residue O), ← map_sub, residue_eq_zero_iff,
    O.valuation_lt_one_iff]
  simp

private theorem w451682 (s : Ωˣ →* (w298074 O)ˣ)
    (hs : ∀ x : Oˣ, s (w729537 O x) = Units.map (w728921 O).toMonoidHom x)
    (u : Ωˣ) : w217738 O s u = 1 ↔ O.valuation ((u : Ω) - 1) < 1 := by
  have w107972 : w674900 O u = 1 ↔ O.valuation (u : Ω) = 1 := by
    rw [Units.ext_iff]
    rfl
  change MonoidAlgebra.single _ _ = MonoidAlgebra.single 1 1 ↔ _
  rw [MonoidAlgebra.single_inj]
  simp only [one_ne_zero, and_false, or_false]
  constructor
  · rintro ⟨w573381, w905690⟩
    obtain ⟨x, rfl⟩ := w320208 O (w107972.mp w573381)
    rw [hs, Units.coe_map] at w905690
    exact (w465679 O x).mp w905690
  · intro h
    have w573381 : O.valuation (u : Ω) = 1 := by
      have := O.valuation.map_add_eq_of_lt_right (x := (u : Ω) - 1) (y := 1)
        (by rwa [map_one])
      rwa [sub_add_cancel, map_one] at this
    refine ⟨w107972.mpr w573381, ?_⟩
    obtain ⟨x, rfl⟩ := w320208 O w573381
    rw [hs, Units.coe_map]
    exact (w465679 O x).mpr h

theorem v927434 : w997846 := by
  intro Ω _ _ O
  obtain ⟨s, hs⟩ := w073730 O
  refine ⟨w549858 O, inferInstance, inferInstance,
    (algebraMap (w298074 O) (w549858 O)).comp (w728921 O),
    w868721 O s, fun y => ?_, fun y y' hy' => ?_⟩
  · simp only [RingHom.comp_apply, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, MonoidAlgebra.single_eq_zero, w728921]
    rw [map_eq_zero_iff _ (algebraMap (ResidueField O) (w298074 O)).injective,
      residue_eq_zero_iff, O.valuation_lt_one_iff]
  · have hχ : ∀ u : Ω, w868721 O s u = 1 ↔ O.valuation (u - 1) < 1 := by
      intro u
      by_cases hu : u = 0
      · subst hu
        simp [w868721]
      · rw [w295807 O s hu]
        exact w451682 O s hs (Units.mk0 u hu)
    have w713276 : w868721 O s y' ≠ 0 := by
      rw [w295807 O s hy']
      exact MonoidAlgebra.single_eq_zero.not.mpr (Units.ne_zero _)
    have hy : w868721 O s y = w868721 O s (y / y') * w868721 O s y' := by
      rw [← map_mul, div_mul_cancel₀ y hy']
    rw [hy, ← hχ]
    exact ⟨fun h => mul_right_cancel₀ w713276 (h.trans (one_mul _).symm),
      fun h => by rw [h, one_mul]⟩

end w439130.V.w121505
