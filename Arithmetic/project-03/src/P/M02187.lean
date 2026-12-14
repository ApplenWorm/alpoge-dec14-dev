module
public import P.M32284

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain Module w439130.w611278.w304846

section w816080

private def w588073 (r : ℝ) (hr : 0 < r) : EReal ≃o EReal where
  toFun x := (r : EReal) * x
  invFun x := ((r⁻¹ : ℝ) : EReal) * x
  left_inv x := by
    simp only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
  right_inv x := by
    simp only [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hr.ne', EReal.coe_one, one_mul]
  map_rel_iff' {x y} := by
    show (r : EReal) * x ≤ r * y ↔ x ≤ y
    constructor
    · intro h
      have h' := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr hr.le))
      simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
        using h'
    · exact fun h => mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hr.le)

private lemma w229761 (r : ℝ) (hr : 0 < r) (x : EReal) :
    w588073 r hr x = (r : EReal) * x := rfl

end w816080

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private lemma w456716 (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
    (h : w'.asIdeal.under (𝓞 K) = w.asIdeal) :
    Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨h.symm⟩
  exact (Ideal.absNorm_pow_inertiaDeg w.asIdeal w'.asIdeal).symm

private lemma w653866 {L'' : Type} [Field L''] [NumberField L''] [Algebra L L'']
    [Algebra K L''] [IsScalarTower K L L''] (w : HeightOneSpectrum (𝓞 K))
    (w' : HeightOneSpectrum (𝓞 L)) (h : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    (w'' : HeightOneSpectrum (𝓞 L'')) (c : L'') :
    w823236 w' w'' c = ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) :
      ℝ) * w823236 w w'' c := by
  have hf : 0 < w'.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
  have hN : (Ideal.absNorm w'.asIdeal : L) =
      algebraMap K L (Ideal.absNorm w.asIdeal : K) ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
    rw [w456716 w w' h, map_natCast, Nat.cast_pow]
  have h₁ : w316878 w' (Ideal.absNorm w'.asIdeal : L) =
      w'.asIdeal.inertiaDeg (𝓞 K) * ((w'.asIdeal.ramificationIdx (𝓞 K) : ℤ) *
        w316878 w (Ideal.absNorm w.asIdeal : K)) := by
    rw [hN, w911015, w950930 w w' h]
  have h₂ : w316878 w'' (algebraMap L L'' (Ideal.absNorm w'.asIdeal : L)) =
      w'.asIdeal.inertiaDeg (𝓞 K) * w316878 w'' (algebraMap K L'' (Ideal.absNorm w.asIdeal : K)) := by
    rw [hN, map_pow, w911015, ← IsScalarTower.algebraMap_apply]
  have h₃ : Real.log (Ideal.absNorm w'.asIdeal) =
      w'.asIdeal.inertiaDeg (𝓞 K) * Real.log (Ideal.absNorm w.asIdeal) := by
    rw [w456716 w w' h, Nat.cast_pow, Real.log_pow]
  simp only [w823236, h₁, h₂, h₃]
  push_cast
  have hf' : (w'.asIdeal.inertiaDeg (𝓞 K) : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  rcases eq_or_ne (w316878 w'' (Ideal.absNorm w.asIdeal : L'') : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp

section w194980

private def w168507 {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {g : ℕ}
    (m : w219925 F E g) (v : HeightOneSpectrum (𝓞 F)) (L' K' : Type) [Field L'] [NumberField L']
    [Algebra F L'] [Field K'] [Algebra F K'] [Algebra L' K'] [Algebra E K']
    (v' : HeightOneSpectrum (𝓞 L')) : EReal :=
  ⨆ (O : ValuationSubring K') (_ : ∀ c : L', algebraMap L' K' c ∈ O ↔ v'.valuation L' c ≤ 1)
    (_ : ∀ a : K', ∃ k : ℕ, algebraMap F K' ((Ideal.absNorm v.asIdeal : F) ^ k) * a ∈ O),
    sInf ((fun t : ℝ => (t : EReal)) '' m.w588572 v v' O)

variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {g : ℕ}

private lemma w488343 (m : w219925 F E g) (v : HeightOneSpectrum (𝓞 F))
    {L' K' : Type} [Field L'] [NumberField L'] [Algebra F L'] [Field K'] [Algebra F K'] [Algebra L' K']
    [Algebra E K'] [IsScalarTower F L' K'] [IsScalarTower F E K'] (v' : HeightOneSpectrum (𝓞 L'))
    (h₁ : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F E K')
      (IsScalarTower.toAlgHom F L' K')))
    (h₂ : IntermediateField.adjoin L' (Set.range (algebraMap E K')) = ⊤) (h₃ : w886516 v v') :
    m.w229363 v ≤ w168507 m v L' K' v' :=
  iInf_le_of_le L' <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le K' <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le_of_le v' <|
    iInf_le_of_le h₁ <| iInf_le_of_le h₂ <| iInf_le_of_le h₃ le_rfl

private lemma w355807 (m : w219925 F E g) (v : HeightOneSpectrum (𝓞 F)) (x : EReal)
    (h : ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra F L'] (K' : Type) [Field K'] [Algebra F K']
      [Algebra L' K'] [Algebra E K'] [IsScalarTower F L' K'] [IsScalarTower F E K']
      (v' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F E K')
        (IsScalarTower.toAlgHom F L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap E K')) = ⊤ → w886516 v v' →
      x ≤ w168507 m v L' K' v') :
    x ≤ m.w229363 v :=
  le_iInf fun L' => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun K' =>
    le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ =>
    le_iInf fun _ => le_iInf fun v' => le_iInf fun h₁ => le_iInf fun h₂ => le_iInf fun h₃ =>
    h L' K' v' h₁ h₂ h₃

end w194980

section BaseChange

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E'] {g : ℕ}

private lemma w788445 (w' : HeightOneSpectrum (𝓞 L)) :
    0 < ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) := by
  have := Ideal.ramificationIdx_pos w'.asIdeal (𝓞 K)
  have := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
  positivity

private lemma w175818 (φ : E →+* E') (m : w219925 K E g) (m' : w219925 L E' g)
    (w721131 : ∀ j, (m'.coord j : E') = φ (m.coord j)) (hcoeff : (m'.coeff : E') = φ m.coeff)
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra L L''] [Field K''] [Algebra L K'']
    [Algebra L'' K''] [Algebra E' K''] [IsScalarTower L L'' K''] (w'' : HeightOneSpectrum (𝓞 L'')) :
    letI : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
    letI : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
    letI : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
    w168507 m' w' L'' K'' w'' = ((w'.asIdeal.ramificationIdx (𝓞 K) *
      w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) * w168507 m w L'' K'' w'' := by
  let : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
  let : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
  let : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
  have : IsScalarTower K L L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hr := w788445 (K := K) w'
  rw [← w229761 _ hr]
  have hK (x : K) : algebraMap K K'' x = algebraMap L K'' (algebraMap K L x) := rfl
  have hN : (Ideal.absNorm w'.asIdeal : L) =
      algebraMap K L (Ideal.absNorm w.asIdeal : K) ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
    rw [w456716 w w' hw, map_natCast, Nat.cast_pow]
  have w365541 : m'.w876779 L'' K'' = m.w876779 L'' K'' := by
    simp only [w219925.w876779, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, w721131, hcoeff]
  simp only [w168507]
  rw [OrderIso.map_iSup]
  refine iSup_congr fun O => ?_
  rw [OrderIso.map_iSup]
  refine iSup_congr fun h₁ => ?_
  have hNO : algebraMap K K'' (Ideal.absNorm w.asIdeal : K) ∈ O := by
    rw [hK, IsScalarTower.algebraMap_apply L L'' K'', map_natCast, map_natCast, h₁,
      ← map_natCast (algebraMap (𝓞 L'') L''), HeightOneSpectrum.valuation_of_algebraMap]
    exact w''.intValuation_le_one _
  have w462571 (k : ℕ) : algebraMap L K'' ((Ideal.absNorm w'.asIdeal : L) ^ k) =
      algebraMap K K'' ((Ideal.absNorm w.asIdeal : K) ^ (w'.asIdeal.inertiaDeg (𝓞 K) * k)) := by
    rw [hN, hK, map_pow, map_pow, map_pow, map_pow, pow_mul]
  rw [OrderIso.map_iSup]
  refine iSup_congr_Prop ⟨fun h a => ?_, fun h a => ?_⟩ fun h₂ => ?_
  · obtain ⟨k, hk⟩ := h a
    exact ⟨w'.asIdeal.inertiaDeg (𝓞 K) * k, by rw [← w462571]; exact hk⟩
  · obtain ⟨k, hk⟩ := h a
    refine ⟨k, ?_⟩
    rw [w462571]
    have hf := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
    obtain ⟨f, hf'⟩ : ∃ f, w'.asIdeal.inertiaDeg (𝓞 K) = f + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hf).symm⟩
    rw [hf', add_mul, one_mul, pow_add, map_mul, mul_assoc]
    exact O.mul_mem _ _ (by rw [map_pow]; exact pow_mem hNO _) hk
  · rw [OrderIso.map_sInf, ← sInf_image]
    simp only [Set.image_image]
    congr 1
    ext x
    simp only [w219925.w588572, w365541, Set.mem_image, Set.mem_ofPred_eq, w229761]
    constructor
    · rintro ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
      exact ⟨w823236 w w'' c, ⟨c, hc, hl, rfl⟩, by rw [w653866 w w' hw,
        EReal.coe_mul]⟩
    · rintro ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
      exact ⟨w823236 w' w'' c, ⟨c, hc, hl, rfl⟩, by rw [w653866 w w' hw,
        EReal.coe_mul]⟩

end BaseChange

section Restrict

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E']

private lemma w387818 {L'' : Type} [Field L''] [NumberField L''] [Algebra L L'']
    [Algebra K L''] [IsScalarTower K L L''] (w : HeightOneSpectrum (𝓞 K))
    (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    (w'' : HeightOneSpectrum (𝓞 L'')) (h : w886516 w' w'') : w886516 w w'' := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw.symm⟩
  intro c
  rw [IsScalarTower.algebraMap_apply K L L'', h, ← HeightOneSpectrum.valuation_liesOver L w w' c]
  exact pow_lt_one_iff (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

omit [NumberField K] [NumberField L] in
private lemma w067298 (φ : E →+* E')
    (hφ : w765773 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    {L'' K'' : Type} [Field L''] [Algebra L L''] [Field K''] [Algebra L K''] [Algebra L'' K'']
    [Algebra E' K''] [IsScalarTower L L'' K''] [IsScalarTower L E' K'']
    (h : IntermediateField.adjoin L'' (Set.range (algebraMap E' K'')) = ⊤) :
    IntermediateField.adjoin L'' (Set.range ((algebraMap E' K'').comp φ)) = ⊤ := by
  set A := IntermediateField.adjoin L'' (Set.range ((algebraMap E' K'').comp φ))
  have hsub : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) ≤
      A.toSubfield.comap (algebraMap E' K'') := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨l, rfl⟩
      change algebraMap E' K'' (algebraMap L E' l) ∈ A
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply L L'' K'']
      exact A.algebraMap_mem _
    · rintro _ ⟨x, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  rw [hφ.2.2] at hsub
  refine eq_top_iff.mpr (h ▸ IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨y, rfl⟩
  exact hsub (Set.mem_univ y)

end Restrict

section w730952

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E'] {g : ℕ}

private lemma w911788 (m : w219925 K E g) (w : HeightOneSpectrum (𝓞 K))
    {L'' K'' F w364360 : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [Field F] [NumberField F] [Algebra K F] [Field w364360]
    [Algebra K w364360] [Algebra F w364360] [Algebra E w364360] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    [IsScalarTower K F w364360] [IsScalarTower K E w364360]
    (w'' : HeightOneSpectrum (𝓞 L'')) (w''' : HeightOneSpectrum (𝓞 F)) (ι : L'' →+* F) (κ : K'' →+* w364360)
    (hι : ∀ x : K, ι (algebraMap K L'' x) = algebraMap K F x)
    (w529410 : ∀ x : E, κ (algebraMap E K'' x) = algebraMap E w364360 x)
    (w709706 : ∀ x : L'', κ (algebraMap L'' K'' x) = algebraMap F w364360 (ι x))
    (e₀ : ℕ) (he₀ : 0 < e₀) (w472461 : ∀ c : L'', w316878 w''' (ι c) = e₀ * w316878 w'' c) :
    w168507 m w F w364360 w''' ≤ w168507 m w L'' K'' w'' := by
  have w856139 : (e₀ : ℝ) ≠ 0 := by exact_mod_cast he₀.ne'
  have w107972 (c : L'') : w'''.valuation F (ι c) ≤ 1 ↔ w''.valuation L'' c ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have h1 : w''.valuation L'' c ≠ 0 := by simpa using hc
    have h2 : w'''.valuation F (ι c) ≠ 0 := by simpa using hc
    have := w472461 c
    simp only [w316878] at this
    rw [← WithZero.log_le_log h1 one_ne_zero, ← WithZero.log_le_log h2 one_ne_zero]
    have he : (0 : ℤ) < e₀ := by exact_mod_cast he₀
    constructor <;> intro h <;> simp only [WithZero.log_one] at h ⊢ <;> nlinarith
  have w574167 (x : K) : κ (algebraMap K K'' x) = algebraMap K w364360 x := by
    rw [IsScalarTower.algebraMap_apply K L'' K'', w709706, hι, ← IsScalarTower.algebraMap_apply]
  have w488733 (c : L'') : w823236 w w''' (ι c) = w823236 w w'' c := by
    simp only [w823236, ← hι, w472461]
    push_cast
    rw [mul_assoc, mul_div_mul_left _ _ w856139]
  let : Algebra L'' F := ι.toAlgebra
  let : Algebra K'' w364360 := κ.toAlgebra
  let : Algebra L'' w364360 := ((algebraMap F w364360).comp ι).toAlgebra
  have : IsScalarTower L'' K'' w364360 := IsScalarTower.of_algebraMap_eq fun x => (w709706 x).symm
  have : IsScalarTower L'' F w364360 := IsScalarTower.of_algebraMap_eq fun x => rfl
  let w806956 : Ω[K''⁄L''] →ₗ[K''] Ω[w364360⁄F] := KaehlerDifferential.map L'' F K'' w364360
  let Ψ : ⋀[K'']^g Ω[K''⁄L''] →ₗ[K''] ⋀[w364360]^g Ω[w364360⁄F] :=
    exteriorPower.alternatingMapLinearEquiv
      { ((exteriorPower.ιMulti w364360 g).toMultilinearMap.restrictScalars K'').compLinearMap
          fun _ => w806956 with
        map_eq_zero_of_eq' := fun v i j w573381 hij =>
          (exteriorPower.ιMulti w364360 g).map_eq_zero_of_eq (fun k => w806956 (v k)) (congrArg w806956 w573381) hij }
  have hΨ (v : Fin g → Ω[K''⁄L'']) :
      Ψ (exteriorPower.ιMulti K'' g v) = exteriorPower.ιMulti w364360 g (fun i => w806956 (v i)) := by
    simp only [Ψ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  have w866059 (x : K'') : w806956 (KaehlerDifferential.D L'' K'' x) = KaehlerDifferential.D F w364360 (κ x) :=
    KaehlerDifferential.map_D L'' F K'' w364360 x
  have w239453 (a : K'') (y : ⋀[w364360]^g Ω[w364360⁄F]) : a • y = κ a • y :=
    (algebraMap_smul w364360 a y).symm
  have w365541 : Ψ (m.w876779 L'' K'') = m.w876779 F w364360 := by
    simp only [w219925.w876779, map_smul, hΨ, w866059, w529410, w239453]
  have w119982 (O : ValuationSubring w364360) (c : L'')
      (h : w052957 (O.comap κ) (algebraMap L'' K'' c) (m.w876779 L'' K'')) :
      w052957 O (algebraMap F w364360 (ι c)) (m.w876779 F w364360) := by
    obtain ⟨n, a, u, ha, hω⟩ := h
    refine ⟨n, fun j => κ (a j), fun j i => Units.map κ.toMonoidHom (u j i), fun j => ha j, ?_⟩
    rw [← w365541, hω, map_smul, w239453, w709706, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, w239453, hΨ]
    congr 2
    funext i
    rw [map_smul, w866059, ← algebraMap_smul w364360, map_inv₀]
    rfl
  simp only [w168507]
  refine iSup_le fun O => iSup_le fun w465270 => iSup_le fun w502098 => ?_
  have p₁ : ∀ c : L'', algebraMap L'' K'' c ∈ O.comap κ ↔ w''.valuation L'' c ≤ 1 := fun c => by
    rw [ValuationSubring.mem_comap, w709706, w465270, w107972]
  have p₂ : ∀ a : K'', ∃ k : ℕ,
      algebraMap K K'' ((Ideal.absNorm w.asIdeal : K) ^ k) * a ∈ O.comap κ := fun a => by
    obtain ⟨k, hk⟩ := w502098 (κ a)
    exact ⟨k, by rw [ValuationSubring.mem_comap, map_mul, w574167]; exact hk⟩
  refine le_iSup_of_le (O.comap κ) (le_iSup_of_le p₁ (le_iSup_of_le p₂ (sInf_le_sInf ?_)))
  rintro _ ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
  exact ⟨w823236 w w''' (ι c), ⟨ι c, (map_ne_zero ι).mpr hc, w119982 O c hl, rfl⟩,
    by rw [w488733]⟩


private lemma w548941 (φ : E →+* E')
    (hφ : w765773 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    (hK : ∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E))
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    (w'' : HeightOneSpectrum (𝓞 L''))
    (h₂ : IntermediateField.adjoin L'' (Set.range (algebraMap E K'')) = ⊤) (h₃ : w886516 w w'') :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra L F) (w364360 : Type) (_ : Field w364360)
      (_ : Algebra L w364360) (_ : Algebra F w364360) (_ : Algebra E' w364360) (_ : IsScalarTower L F w364360)
      (_ : IsScalarTower L E' w364360) (w''' : HeightOneSpectrum (𝓞 F)) (ι : L'' →+* F) (κ : K'' →+* w364360)
      (e₀ : ℕ),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L E' w364360)
        (IsScalarTower.toAlgHom L F w364360)) ∧
      IntermediateField.adjoin F (Set.range (algebraMap E' w364360)) = ⊤ ∧ w886516 w' w''' ∧
      (∀ x : K, ι (algebraMap K L'' x) = algebraMap L F (algebraMap K L x)) ∧
      (∀ x : E, κ (algebraMap E K'' x) = algebraMap E' w364360 (φ x)) ∧
      (∀ x : L'', κ (algebraMap L'' K'' x) = algebraMap F w364360 (ι x)) ∧
      0 < e₀ ∧ ∀ c : L'', w316878 w''' (ι c) = e₀ * w316878 w'' c := by
  obtain ⟨F, _, _, ι, ι₂, w''', e₀, hι, hab, he₀, w472461⟩ := w986395 w w' hw w'' h₃
  letI : Algebra L F := ι₂.toAlgebra
  obtain ⟨w364360, _, _, _, _, _, _, κ, hi, ha, w529410, w709706⟩ := w753737 φ hφ hK h₂ ι ι₂ hι
  exact ⟨F, _, _, _, w364360, _, _, _, _, _, _, w''', ι, κ, e₀, hi, ha, hab, hι, w529410, w709706, he₀, w472461⟩

private lemma w212431 (φ : E →+* E')
    (hφ : w765773 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    (hK : ∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E))
    (m : w219925 K E g) (m' : w219925 L E' g)
    (w721131 : ∀ j, (m'.coord j : E') = φ (m.coord j)) (hcoeff : (m'.coeff : E') = φ m.coeff)
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    (w'' : HeightOneSpectrum (𝓞 L''))
    (h₂ : IntermediateField.adjoin L'' (Set.range (algebraMap E K'')) = ⊤) (h₃ : w886516 w w'') :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra L F) (w364360 : Type) (_ : Field w364360)
      (_ : Algebra L w364360) (_ : Algebra F w364360) (_ : Algebra E' w364360) (_ : IsScalarTower L F w364360)
      (_ : IsScalarTower L E' w364360) (w''' : HeightOneSpectrum (𝓞 F)),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L E' w364360)
        (IsScalarTower.toAlgHom L F w364360)) ∧
      IntermediateField.adjoin F (Set.range (algebraMap E' w364360)) = ⊤ ∧ w886516 w' w''' ∧
      w168507 m' w' F w364360 w''' ≤ ((w'.asIdeal.ramificationIdx (𝓞 K) *
        w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) * w168507 m w L'' K'' w'' := by
  obtain ⟨F, _, _, _, w364360, _, _, _, _, _, _, w''', ι, κ, e₀, hi, ha, hab, hι, w529410, w709706, he₀, w472461⟩ :=
    w548941 φ hφ hK w w' hw w'' h₂ h₃
  refine ⟨F, _, _, _, w364360, _, _, _, _, _, _, w''', hi, ha, hab, ?_⟩
  let : Algebra K F := ((algebraMap L F).comp (algebraMap K L)).toAlgebra
  let : Algebra K w364360 := ((algebraMap L w364360).comp (algebraMap K L)).toAlgebra
  let : Algebra E w364360 := ((algebraMap E' w364360).comp φ).toAlgebra
  have : IsScalarTower K F w364360 := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap L w364360 (algebraMap K L x) = _
    rw [IsScalarTower.algebraMap_apply L F w364360]
    rfl
  have : IsScalarTower K E w364360 := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap L w364360 (algebraMap K L x) = algebraMap E' w364360 (φ (algebraMap K E x))
    rw [IsScalarTower.algebraMap_apply L E' w364360, ← RingHom.comp_apply φ, hφ.1, RingHom.comp_apply]
  have hr := w788445 (K := K) w'
  rw [w175818 φ m m' w721131 hcoeff w w' hw w''']
  exact (w588073 _ hr).monotone (w911788 m w w'' w''' ι κ hι w529410 w709706 e₀ he₀ w472461)

end w730952

theorem w338888 : w258655 := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hK m m' _ _ w721131 hcoeff w w' hw
  have hr := w788445 (K := K) w'
  rw [← w229761 _ hr]
  apply le_antisymm
  · rw [← OrderIso.symm_apply_le]
    refine w355807 m w _ fun L'' _ _ _ K'' _ _ _ _ _ _ w'' _ h₂ h₃ => ?_
    obtain ⟨F, _, _, _, w364360, _, _, _, _, _, _, w''', hi, ha, hab, hle⟩ :=
      w212431 φ hφ hK m m' w721131 hcoeff w w' hw w'' h₂ h₃
    rw [OrderIso.symm_apply_le, w229761]
    exact (w488343 m' w' w''' hi ha hab).trans hle
  · refine w355807 m' w' _ fun L'' _ _ _ K'' _ _ _ _ _ _ w'' h₁ h₂ h₃ => ?_
    let : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
    let : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
    let : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
    have : IsScalarTower K L L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower K L'' K'' := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap L K'' (algebraMap K L x) = _
      rw [IsScalarTower.algebraMap_apply L L'' K'']
      rfl
    have : IsScalarTower K E K'' := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap L K'' (algebraMap K L x) = algebraMap E' K'' (φ (algebraMap K E x))
      rw [IsScalarTower.algebraMap_apply L E' K'', ← RingHom.comp_apply φ, hφ.1, RingHom.comp_apply]
    have : FiniteDimensional K L'' := Module.Finite.of_restrictScalars_finite ℚ K L''
    have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E K'')
        (IsScalarTower.toAlgHom K L'' K'')) :=
      w950644 (w144675 hK) (AlgHom.toRingHom _)
    rw [w175818 φ m m' w721131 hcoeff w w' hw w'', ← w229761 _ hr]
    exact (w588073 _ hr).monotone (w488343 m w w'' hinj
      (w067298 φ hφ h₂) (w387818 w w' hw w'' h₃))

end w439130.w611278
