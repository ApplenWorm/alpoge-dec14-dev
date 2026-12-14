module
public import P.M50325
public import P.M45952

@[expose] public section

noncomputable section

namespace w439130.w611278

open Topology Filter w564651

private theorem w929489 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (F : IntermediateField L' K') (O : ValuationSubring K')
    (w257657 : IsDiscreteValuationRing (O.comap (algebraMap F K'))) :
    ∃ ϖ ∈ F, ϖ ≠ 0 ∧ O.valuation ϖ < 1 ∧
      ∀ y ∈ F, y ≠ 0 → ∃ n : ℤ, O.valuation y = O.valuation ϖ ^ n := by
  set R := O.comap (algebraMap F K') with hR
  have hunit : ∀ u : Rˣ, O.valuation (((u : R) : F) : K') = 1 := by
    intro u
    have h1 : O.valuation (((u : R) : F) : K') ≤ 1 := (O.valuation_le_one_iff _).2 (u : R).2
    have h2 : O.valuation ((((u⁻¹ : Rˣ) : R) : F) : K') ≤ 1 :=
      (O.valuation_le_one_iff _).2 ((u⁻¹ : Rˣ) : R).2
    have h3 : (((u : R) : F) : K') * ((((u⁻¹ : Rˣ) : R) : F) : K') = 1 := by
      change ((((u * u⁻¹ : Rˣ) : R) : F) : K') = 1
      rw [mul_inv_cancel]
      rfl
    have h4 := congrArg O.valuation h3
    rw [map_mul, map_one] at h4
    refine le_antisymm h1 ?_
    calc (1 : O.ValueGroup) = _ := h4.symm
      _ ≤ O.valuation (((u : R) : F) : K') * 1 := by gcongr
      _ = _ := mul_one _
  obtain ⟨w282519, w845218⟩ := IsDiscreteValuationRing.exists_irreducible R
  have w083233 : ∀ x : R, x ≠ 0 →
      ∃ n : ℕ, O.valuation ((x : F) : K') = O.valuation (((w282519 : R) : F) : K') ^ n := by
    intro x hx
    obtain ⟨n, u, hxu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx w845218
    refine ⟨n, ?_⟩
    have : ((x : F) : K') = (((u : R) : F) : K') * (((w282519 : R) : F) : K') ^ n := by
      rw [hxu]; simp
    rw [this, map_mul, map_pow, hunit, one_mul]
  refine ⟨((w282519 : R) : F), ((w282519 : R) : F).2, ?_, ?_, ?_⟩
  · intro h
    exact w845218.ne_zero (Subtype.ext (Subtype.ext (by simpa using h)))
  · have h1 : O.valuation (((w282519 : R) : F) : K') ≤ 1 := (O.valuation_le_one_iff _).2 (w282519 : R).2
    refine lt_of_le_of_ne h1 fun h => w845218.not_isUnit ?_
    have w713276 : ((w282519 : R) : F) ≠ 0 := fun h0 => w845218.ne_zero (Subtype.ext h0)
    have hinv : (((w282519 : R) : F)⁻¹ : F) ∈ R := by
      change ((((w282519 : R) : F)⁻¹ : F) : K') ∈ O
      rw [← O.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, h, inv_one]
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ w713276)⟩
  · intro y hy hy0
    rcases R.mem_or_inv_mem ⟨y, hy⟩ with h | h
    · have w713276 : (⟨⟨y, hy⟩, h⟩ : R) ≠ 0 := fun h0 =>
        hy0 (congrArg (fun r : R => ((r : F) : K')) h0)
      obtain ⟨n, hn⟩ := w083233 _ w713276
      exact ⟨n, by rw [zpow_natCast]; exact hn⟩
    · have w713276 : (⟨(⟨y, hy⟩ : F)⁻¹, h⟩ : R) ≠ 0 := by
        intro h0
        have h1 := congrArg (fun r : R => ((r : F) : K')) h0
        simp only [IntermediateField.coe_inv, ZeroMemClass.coe_zero, inv_eq_zero] at h1
        exact hy0 h1
      obtain ⟨n, hn⟩ := w083233 _ w713276
      refine ⟨-(n : ℤ), ?_⟩
      have : O.valuation y⁻¹ = O.valuation (((w282519 : R) : F) : K') ^ n := by simpa using hn
      rw [zpow_neg, zpow_natCast, ← this, map_inv₀, inv_inv]

private theorem w381318 {L' K' Γ : Type} [Field L'] [Field K']
    [Algebra L' K'] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K' Γ)
    (F : IntermediateField L' K') [FiniteDimensional F K'] {ϖ : K'} (w845218 : ϖ ≠ 0)
    (w783453 : v ϖ < 1) (w107972 : ∀ y ∈ F, y ≠ 0 → ∃ n : ℤ, v y = v ϖ ^ n) (z : K')
    (hz : z ≠ 0) :
    ∃ n : ℕ, v ϖ ^ n < v z := by
  by_contra hcon
  push Not at hcon
  have w041374 : 0 < v ϖ := v.pos_iff.2 w845218
  have hzpos : 0 < v z := v.pos_iff.2 hz
  have w922698 : v z ≤ 1 := (hcon 1).trans (by simpa using w783453.le)
  have w036682 : ∀ c ∈ F, c ≠ 0 → v z < v c := by
    intro c hc hc0
    obtain ⟨k, hk⟩ := w107972 c hc hc0
    rw [hk]
    calc v z ≤ v ϖ ^ (k.toNat + 1) := hcon _
      _ = v ϖ ^ ((k.toNat + 1 : ℕ) : ℤ) := (zpow_natCast _ _).symm
      _ < v ϖ ^ k := zpow_lt_zpow_right_of_lt_one₀ w041374 w783453 (by omega)
  have hint : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  have hp0 : minpoly F z ≠ 0 := minpoly.ne_zero hint
  have w432456 : Polynomial.aeval z (minpoly F z) = 0 := minpoly.aeval F z
  rw [Polynomial.aeval_eq_sum_range] at w432456
  set p := minpoly F z with hp
  set i0 := p.natTrailingDegree with w359959
  have w802658 : i0 ∈ Finset.range (p.natDegree + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.natTrailingDegree_le_natDegree p))
  have hc0 : p.coeff i0 ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp0
  rw [← Finset.add_sum_erase _ _ w802658] at w432456
  have ht : v (p.coeff i0 • z ^ i0) ≠ 0 := by
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_ne_zero ?_ (pow_ne_zero _ hzpos.ne')
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 hc0
  have hlt : v (∑ i ∈ (Finset.range (p.natDegree + 1)).erase i0, p.coeff i • z ^ i) <
      v (p.coeff i0 • z ^ i0) := by
    refine v.map_sum_lt ht fun i hi => ?_
    obtain ⟨w713276, -⟩ := Finset.mem_erase.1 hi
    by_cases hci : p.coeff i = 0
    · rw [hci, zero_smul, map_zero]
      exact zero_lt_iff.2 ht
    have hgt : i0 < i :=
      lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_ne_zero hci) (Ne.symm w713276)
    obtain ⟨m, rfl⟩ : ∃ m, i = i0 + m + 1 := ⟨i - i0 - 1, by omega⟩
    have hba : v z * v (algebraMap F K' (p.coeff (i0 + m + 1))) <
        v (algebraMap F K' (p.coeff i0)) := by
      have hq := w036682 ((algebraMap F K' (p.coeff i0)) / (algebraMap F K' (p.coeff (i0 + m + 1))))
        (by simp only [← map_div₀]; exact (p.coeff i0 / p.coeff (i0 + m + 1)).2)
        (div_ne_zero ((map_ne_zero _).2 hc0) ((map_ne_zero _).2 hci))
      rw [map_div₀] at hq
      have w702062 : 0 < v (algebraMap F K' (p.coeff (i0 + m + 1))) :=
        v.pos_iff.2 ((map_ne_zero _).2 hci)
      exact (lt_div_iff₀ w702062).1 hq
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, map_pow]
    have w172296 : v z ^ m ≤ 1 := pow_le_one₀ zero_le w922698
    calc v (algebraMap F K' (p.coeff (i0 + m + 1))) * v z ^ (i0 + m + 1)
        = (v z * v (algebraMap F K' (p.coeff (i0 + m + 1)))) * v z ^ m * v z ^ i0 := by
          rw [pow_succ, pow_add]; ac_rfl
      _ ≤ (v z * v (algebraMap F K' (p.coeff (i0 + m + 1)))) * 1 * v z ^ i0 := by gcongr
      _ < v (algebraMap F K' (p.coeff i0)) * v z ^ i0 := by
        rw [mul_one]
        exact mul_lt_mul_of_pos_right hba (pow_pos hzpos _)
  have := congrArg v w432456
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_zero] at this
  exact ht this

theorem w072009 : w607637 := by
  classical
  intro L' K' _ _ _ _ F O w257657 hfin D hDF w463900
  let v := O.valuation
  let M := UniformSpace.Completion (WithVal v)
  let ι : K' →+* M := UniformSpace.Completion.coeRingHom.comp (WithVal.equiv v).symm.toRingHom
  let w053979 : Algebra K' M := ι.toAlgebra
  let w537042 : Algebra L' M := (ι.comp (algebraMap L' K')).toAlgebra
  have w719260 : @IsScalarTower L' K' M _ w053979.toSMul w537042.toSMul :=
    @IsScalarTower.of_algebraMap_eq L' K' M _ _ _ _ w053979 w537042 fun _ => rfl
  let _ := w537042
  have w485233 : ∀ x : K', Valued.v (ι x) = v x := fun x => Valued.valuedCompletion_apply _
  obtain ⟨ϖ, w865442, w845218, w783453, w694374⟩ := w929489 F O w257657
  have w188711 := w381318 v F w845218 w783453 w694374
  let A : IntermediateField L' M := F.map (@IsScalarTower.toAlgHom L' K' M _ _ _ _ w053979 w537042 w719260)
  have w207513 : ∀ a, a ∈ A ↔ ∃ y ∈ F, ι y = a := fun a => IntermediateField.mem_map F
  have w793743 : ι ϖ ∈ A := (w207513 _).2 ⟨ϖ, w865442, rfl⟩
  have w452736 : ι ϖ ≠ 0 := (map_ne_zero ι).2 w845218
  have w237831 : Valued.v (ι ϖ) < 1 := by rw [w485233]; exact w783453
  have w823260 : ∀ a ∈ A, a ≠ 0 → ∃ n : ℤ, Valued.v a = Valued.v (ι ϖ) ^ n := by
    intro a ha ha0
    obtain ⟨y, hy, rfl⟩ := (w207513 a).1 ha
    have hy0 : y ≠ 0 := by rintro rfl; exact ha0 (map_zero ι)
    obtain ⟨n, hn⟩ := w694374 y hy hy0
    exact ⟨n, by rw [w485233, w485233, hn]⟩
  have w473490 : ∀ z : M, z ≠ 0 → ∃ n : ℕ, Valued.v (ι ϖ) ^ n < Valued.v z := by
    intro z hz
    obtain ⟨a, ⟨w, rfl⟩, ha⟩ :=
      w033507 (UniformSpace.Completion.denseRange_coe z) hz
    have hw : ι (WithVal.equiv v w) = (w : M) := rfl
    have hw0 : WithVal.equiv v w ≠ 0 := by
      rintro h
      apply hz
      rw [← (Valued.v : Valuation M O.ValueGroup).zero_iff, ← ha, ← hw, h, map_zero, map_zero]
    obtain ⟨n, hn⟩ := w188711 _ hw0
    refine ⟨n, ?_⟩
    rw [← ha, ← hw, w485233, w485233]
    exact hn
  let d : M → M := fun m => if h : ∃ y : F, ι y = m then ι (D h.choose) else 0
  have hd : ∀ y ∈ F, d (ι y) = ι (D y) := by
    intro y hy
    have h : ∃ y' : F, ι y' = ι y := ⟨⟨y, hy⟩, rfl⟩
    simp only [d, h, ↓reduceDIte]
    rw [ι.injective h.choose_spec]
  have w143579 : ∀ a ∈ A, d a ∈ A := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := (w207513 a).1 ha
    rw [hd y hy]
    exact (w207513 _).2 ⟨D y, hDF y hy, rfl⟩
  have w081924 : ∀ a ∈ A, ∀ b ∈ A, d (a + b) = d a + d b := by
    intro a ha b hb
    obtain ⟨y, hy, rfl⟩ := (w207513 a).1 ha
    obtain ⟨z, hz, rfl⟩ := (w207513 b).1 hb
    rw [← map_add, hd _ (F.add_mem hy hz), hd y hy, hd z hz, map_add, map_add]
  have hmul : ∀ a ∈ A, ∀ b ∈ A, d (a * b) = a * d b + b * d a := by
    intro a ha b hb
    obtain ⟨y, hy, rfl⟩ := (w207513 a).1 ha
    obtain ⟨z, hz, rfl⟩ := (w207513 b).1 hb
    rw [← map_mul, hd _ (F.mul_mem hy hz), hd y hy, hd z hz, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul]
  have w239453 : ∀ (c : L'), ∀ a ∈ A, d (algebraMap L' M c * a) = algebraMap L' M c * d a := by
    intro c a ha
    obtain ⟨y, hy, rfl⟩ := (w207513 a).1 ha
    have hc : algebraMap L' M c = ι (algebraMap L' K' c) := rfl
    rw [hc, ← map_mul, hd _ (F.mul_mem (F.algebraMap_mem c) hy), hd y hy, Derivation.leibniz,
      Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul, map_mul]
  have hbound : ∀ a ∈ A, Valued.v (d a) ≤ Valued.v a := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := (w207513 a).1 ha
    rw [hd y hy, w485233, w485233]
    by_cases hy0 : y = 0
    · rw [hy0, map_zero]
    · have h1 : v (y⁻¹ * D y) ≤ 1 := (O.valuation_le_one_iff _).2 (w463900 y hy hy0)
      have h2 : D y = y * (y⁻¹ * D y) := by rw [← mul_assoc, mul_inv_cancel₀ hy0, one_mul]
      rw [h2, map_mul]
      exact mul_le_of_le_one_right' h1
  obtain ⟨w939101, w051249, w249781⟩ :=
    w750081 A d w143579 w081924 hmul w239453 hbound
  refine ⟨M, inferInstance, w537042, w053979, w719260,
    (Valued.v : Valuation M O.ValueGroup).valuationSubring,
    w340212 A, w939101, ?_, w856239 A, ?_,
    w237666 A w793743 w452736 w237831 w823260,
    w432509 A w793743 w452736 w237831 w823260 w473490, ?_⟩
  · ext x
    rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
    change Valued.v (ι x) ≤ 1 ↔ x ∈ O
    rw [w485233]
    exact O.valuation_le_one_iff x
  · intro y hy
    exact (w051249 _ ((w207513 _).2 ⟨y, y.2, rfl⟩) hy).trans (hd y y.2)
  · intro y hy0
    rw [Valuation.mem_valuationSubring_iff]
    have w049452 : Valued.v (y : M) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]
      exact fun h => hy0 (Subtype.ext h)
    have hcoe : ((y⁻¹ * w939101 y : w340212 A) : M) = (y : M)⁻¹ * (w939101 y : M) := by
      push_cast; rfl
    rw [hcoe, map_mul, map_inv₀]
    calc (Valued.v (y : M))⁻¹ * Valued.v ((w939101 y : w340212 A) : M)
        ≤ (Valued.v (y : M))⁻¹ * Valued.v (y : M) := by gcongr; exact w249781 y
      _ = 1 := inv_mul_cancel₀ w049452

end w439130.w611278
