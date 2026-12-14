module
public import P.M65650

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain

open scoped TensorProduct

private theorem w256606 {g : ℕ} {L K L' K' : Type} [Field L] [Field K]
    [Algebra L K] [Field L'] [Algebra L L'] [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K']
    [IsScalarTower L L' K'] [IsScalarTower L K K'] {x : Fin g → K} (hx : IsTranscendenceBasis L x)
    (hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')))
    (hadj : IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤) :
    IsTranscendenceBasis L' fun j => algebraMap K K' (x j) := by
  classical
  set y : Fin g → K' := fun j => algebraMap K K' (x j) with hy
  let G : L' ⊗[L] K →ₐ[L'] K' := Algebra.TensorProduct.lift (Algebra.ofId L' K')
    (IsScalarTower.toAlgHom L K K') (fun _ _ => Commute.all _ _)
  have hG : Function.Injective G := by
    have h : ∀ z, G z = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
        (IsScalarTower.toAlgHom L L' K') (Algebra.TensorProduct.comm L L' K z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a k => simp [G, mul_comm]
      | add u v hu w573381 => rw [map_add, map_add, map_add, hu, w573381]
    intro u v huv
    rw [h, h] at huv
    exact (Algebra.TensorProduct.comm L L' K).injective (hinj huv)
  let T : L' ⊗[L] MvPolynomial (Fin g) L →ₐ[L'] L' ⊗[L] K :=
    Algebra.TensorProduct.map (AlgHom.id L' L') (MvPolynomial.aeval x)
  have hT : Function.Injective T :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := L') (MvPolynomial.aeval x).toLinearMap
      hx.1
  have hcomp : MvPolynomial.aeval y =
      (G.comp T).comp (MvPolynomial.algebraTensorAlgEquiv L L').symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [T, G, y]
  have hind : AlgebraicIndependent L' y := by
    change Function.Injective (MvPolynomial.aeval y)
    rw [hcomp]
    exact hG.comp (hT.comp (AlgEquiv.injective _))
  rw [hind.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin L' (Set.range y) with hE
  have hmem : ∀ s : Algebra.adjoin L (Set.range x), algebraMap K K' s ∈ E := by
    have hle : Algebra.adjoin L (Set.range x) ≤
        ((E.restrictScalars L).toSubalgebra).comap (IsScalarTower.toAlgHom L K K') := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact IntermediateField.subset_adjoin L' _ ⟨j, rfl⟩
    intro s
    exact hle s.2
  let ψ : Algebra.adjoin L (Set.range x) →+* E :=
    ((algebraMap K K').comp (algebraMap _ K)).codRestrict E (fun s => hmem s)
  have hψ : Function.Injective ψ := by
    intro a b hab
    have := congrArg (fun z : E => (z : K')) hab
    exact Subtype.ext ((algebraMap K K').injective this)
  have halg : ∀ k : K, IsAlgebraic E (algebraMap K K' k) := by
    intro k
    obtain ⟨p, hp0, hpk⟩ := hx.isAlgebraic.isAlgebraic k
    refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff hψ).2 hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have h1 : (algebraMap E K').comp ψ = (algebraMap K K').comp (algebraMap _ K) := rfl
    rw [h1, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpk, map_zero]
  have htop : IntermediateField.adjoin E (Set.range (algebraMap K K')) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin L' (Set.range (algebraMap K K')) := by
      rw [hadj]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin L' (Set.range (algebraMap K K')) ≤
        (IntermediateField.adjoin E (Set.range (algebraMap K K'))).restrictScalars L' :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin E _)
    exact hle hz
  have hA := IntermediateField.isAlgebraic_adjoin (K := E) (S := Set.range (algebraMap K K'))
    (by rintro _ ⟨k, rfl⟩; exact (halg k).isIntegral)
  rw [htop] at hA
  exact ⟨fun z => by
    simpa using (hA.isAlgebraic ⟨z, IntermediateField.mem_top⟩).algHom
      (⊤ : IntermediateField E K').val⟩

private theorem w369067 {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L']
    [Algebra L L'] [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (R : Subalgebra L K) (hR : R.FG) (hK : IsFractionRing R K)
    (hadj : IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤) :
    (⊤ : IntermediateField L' K').FG := by
  classical
  obtain ⟨s, hs⟩ := hR
  refine ⟨s.image (algebraMap K K'), ?_⟩
  set F := IntermediateField.adjoin L' (↑(s.image (algebraMap K K')) : Set K') with hF
  have w845738 : ∀ r ∈ R, algebraMap K K' r ∈ F := by
    intro r hr
    rw [← hs] at hr
    induction hr using Algebra.adjoin_induction with
    | mem y hy =>
      exact IntermediateField.subset_adjoin _ _
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hy)))
    | algebraMap c =>
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply L L' K']
      exact F.algebraMap_mem _
    | add y z _ _ hy hz => rw [map_add]; exact F.add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact F.mul_mem hy hz
  rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
  rintro _ ⟨k, rfl⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) k
  rw [map_div₀]
  exact F.div_mem (w845738 _ a.2) (w845738 _ b.2)

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem w567497 {g : ℕ} {L' K' : Type} [Field L'] [CharZero L']
    [Field K'] [Algebra L' K'] {x : Fin g → K'} (hx : IsTranscendenceBasis L' x) :
    exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K' (x j)) ≠ 0 := by
  classical
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  let A := Algebra.adjoin L' (Set.range x)
  let E := IntermediateField.adjoin L' (Set.range x)
  have : Algebra.IsAlgebraic E K' := hx.isAlgebraic_field
  have : Algebra.IsSeparable E K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale E K' := Algebra.FormallyEtale.of_isSeparable E K'
  have : Algebra.FormallyEtale A E := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyEtale A K' := Algebra.FormallyEtale.comp A E K'
  have hbc : IsBaseChange K' (KaehlerDifferential.map L' L' A K') :=
    KaehlerDifferential.isBaseChange_of_formallyEtale L' A K'
  let e := hx.1.aevalEquiv
  have he : ∀ i,
      e (MvPolynomial.X i) = ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ := by
    intro i
    apply Subtype.ext
    simp [e]
  let dA : Fin g → Derivation L' A A := fun j =>
    Derivation.mk' ((e.toLinearMap).comp ((MvPolynomial.pderiv j).toLinearMap.comp
      e.symm.toLinearMap)) (fun a b => by
        show e (MvPolynomial.pderiv j (e.symm (a * b))) =
          a • e (MvPolynomial.pderiv j (e.symm b)) + b • e (MvPolynomial.pderiv j (e.symm a))
        simp only [smul_eq_mul, map_mul, Derivation.leibniz, map_add, AlgEquiv.apply_symm_apply])
  let φ : Fin g → Module.Dual K' (Ω[K'⁄L']) := fun j =>
    hbc.lift ((Algebra.linearMap A K').comp (dA j).liftKaehlerDifferential)
  have hφ : ∀ i j, φ j (KaehlerDifferential.D L' K' (x i)) = if i = j then 1 else 0 := by
    intro i j
    have hD : KaehlerDifferential.D L' K' (x i) = KaehlerDifferential.map L' L' A K'
        (KaehlerDifferential.D L' A ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩) := by
      rw [KaehlerDifferential.map_D]; rfl
    rw [hD]
    simp only [φ]
    rw [IsBaseChange.lift_eq]
    simp only [LinearMap.coe_comp, Function.comp_apply, Derivation.liftKaehlerDifferential_comp_D]
    rw [← he]
    change algebraMap A K' (e (MvPolynomial.pderiv j (e.symm (e (MvPolynomial.X i))))) = _
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.pderiv_X]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  intro h0
  have := congrArg (fun ω => exteriorPower.pairingDual K' (Ω[K'⁄L']) g
    (exteriorPower.ιMulti K' g φ) ω) h0
  simp only [exteriorPower.pairingDual_ιMulti_ιMulti, map_zero, hφ] at this
  have h1 : (Matrix.of fun i j : Fin g => if i = j then (1 : K') else 0) = 1 := by
    ext i j; simp [Matrix.one_apply]
  rw [h1, Matrix.det_one] at this
  exact one_ne_zero this

private theorem w556581 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {c : L} (hc : c ≠ 0) (h : w.valuation L c ≤ 1) :
    0 ≤ w316878 w c := by
  have h0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have := (WithZero.log_le_log h0 one_ne_zero).2 h
  simp only [WithZero.log_one] at this
  unfold w316878
  omega

private theorem w433246 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {c t : L} (hc : c ≠ 0) (ht : t ≠ 0) (k : ℕ)
    (h : w.valuation L (t ^ k / c) ≤ 1) : w316878 w c ≤ k * w316878 w t := by
  have hc0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have w846707 : w.valuation L (t ^ k) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ ht)
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hc0)] at h
  have := (WithZero.log_le_log w846707 hc0).2 h
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul] at this
  unfold w316878
  linarith

public theorem w207830 : w632990 := by
  intro hG g L K _ _ _ _ m w L' _ _ _ K' _ _ _ _ _ _ w' hinj hadj w448920
  set x' : Fin g → K' := fun j => algebraMap K K' (m.coord j : K) with w634853
  have hx' : IsTranscendenceBasis L' x' :=
    w256606 m.isTranscendenceBasis hinj hadj
  have hfg : (⊤ : IntermediateField L' K').FG :=
    w369067 m.ring m.w045900 m.isFractionRing hadj
  set N : L := (Ideal.absNorm w.asIdeal : L) with w902749
  have w595136 : N ≠ 0 := by
    rw [w902749, Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have w606045 : w.valuation L N < 1 := by
    have h := (w.valuation_lt_one_iff_mem (K := L) (Ideal.absNorm w.asIdeal : 𝓞 L)).2
      (Ideal.absNorm_mem _)
    simpa [w902749] using h
  set t : L' := algebraMap L L' N with w709570
  have w846707 : t ≠ 0 := (map_ne_zero _).2 w595136
  have htv : w'.valuation L' t < 1 := (w448920 N).2 w606045
  obtain ⟨O, w594065, w087399, b, w055743, hb⟩ := hG L' K' g x' hx' hfg w' t w846707 htv
  have w473490 : ∀ a : K', ∃ k : ℕ, algebraMap L K' (N ^ k) * a ∈ O := by
    intro a
    obtain ⟨k, hk⟩ := w087399 a
    refine ⟨k, ?_⟩
    rwa [IsScalarTower.algebraMap_apply L L' K', map_pow]
  set f' : K' := algebraMap K K' (m.coeff : K) with w896053
  have w413340 : f' ≠ 0 := by
    rw [w896053]
    refine (map_ne_zero _).2 ?_
    exact_mod_cast m.coeff_ne_zero
  have w288221 : ∀ j, x' j ≠ 0 := fun j => hx'.1.ne_zero j
  have w437587 := w567497 hx'
  have w365541 : m.w876779 L' K' =
      f' • exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K' (x' j)) := rfl
  refine ⟨_, O, w594065, w473490, ?_, ?_, rfl⟩
  · set u : Fin g → K'ˣ := fun j => Units.mk0 (x' j) (w288221 j) with w657862
    set P : K' := ∏ j, x' j with w799076
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => w288221 j
    have w463900 : exteriorPower.ιMulti K' g
        (fun i => ((u i : K')⁻¹) • KaehlerDifferential.D L' K' (u i : K')) =
        P⁻¹ • exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K' (x' j)) := by
      have := (exteriorPower.ιMulti K' g (M := Ω[K'⁄L'])).toMultilinearMap.map_smul_univ
        (fun i => (x' i)⁻¹) (fun j => KaehlerDifferential.D L' K' (x' j))
      simp only [AlternatingMap.coe_multilinearMap] at this
      simp only [w657862, Units.val_mk0, w799076]
      rw [this, Finset.prod_inv_distrib]
    obtain ⟨k, hk⟩ := w087399 (f' * P)
    have w256465 : algebraMap L' K' (t ^ k) ≠ 0 := (map_ne_zero _).2 (pow_ne_zero _ w846707)
    refine ⟨_, (t ^ k)⁻¹, inv_ne_zero (pow_ne_zero _ w846707),
      ⟨1, fun _ => _, fun _ => u, fun _ => hk, ?_⟩, rfl⟩
    rw [w365541, Fin.sum_univ_one, w463900, smul_smul, smul_smul, map_inv₀]
    congr 1
    field_simp
  · obtain ⟨k, hk⟩ := w087399 (b * f'⁻¹)
    set p : ℝ := (w316878 w N : ℝ) with w218842
    set q : ℝ := (w316878 w' t : ℝ) with w072005
    have hp : 0 ≤ p := by
      rw [w218842]; exact_mod_cast w556581 w w595136 w606045.le
    have hq : 0 ≤ q := by
      rw [w072005]; exact_mod_cast w556581 w' w846707 htv.le
    have hl : 0 ≤ Real.log (Ideal.absNorm w.asIdeal) := Real.log_natCast_nonneg _
    refine ⟨-((k * q) * p / q) * Real.log (Ideal.absNorm w.asIdeal), ?_⟩
    rintro s ⟨c, hc0, hc, rfl⟩
    obtain ⟨a, w278159, ha⟩ := hb _ _ hc
    rw [w365541] at ha
    have w741467 : f' = algebraMap L' K' c * b * a := smul_left_injective K' w437587 ha
    have hc' : algebraMap L' K' c ≠ 0 := (map_ne_zero _).2 hc0
    have hmem : algebraMap L' K' (t ^ k / c) ∈ O := by
      have : algebraMap L' K' (t ^ k / c) = algebraMap L' K' (t ^ k) * (b * f'⁻¹) * a := by
        rw [w741467, map_div₀]
        have ha0 : a ≠ 0 := by
          rintro rfl
          exact w413340 (by rw [w741467, mul_zero])
        field_simp
      rw [this]
      exact O.mul_mem _ _ hk w278159
    have w472461 := w433246 w' hc0 w846707 k ((w594065 _).1 hmem)
    have w955860 : (w316878 w' c : ℝ) ≤ k * q := by
      rw [w072005]; exact_mod_cast w472461
    unfold w823236
    rw [← w709570]
    have key : (w316878 w' c : ℝ) * p / q ≤ (k * q) * p / q :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right w955860 hp) hq
    rw [neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right key hl)

end w439130.w611278
