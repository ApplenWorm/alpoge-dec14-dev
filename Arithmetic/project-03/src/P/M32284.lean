module
public import P.M12422

@[expose] public section

noncomputable section

namespace w439130.w611278.w304846

open NumberField IsDedekindDomain Module

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem w911015 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F)
    (k : ℕ) : w316878 v (x ^ k) = k * w316878 v x := by
  simp [w316878, map_pow, WithZero.log_pow]

theorem w950930 (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
    (h : w'.asIdeal.under (𝓞 K) = w.asIdeal) (x : K) :
    w316878 w' (algebraMap K L x) = (w'.asIdeal.ramificationIdx (𝓞 K) : ℤ) * w316878 w x := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨h.symm⟩
  simp only [w316878]
  rw [← HeightOneSpectrum.valuation_liesOver L w w' x, WithZero.log_pow, nsmul_eq_mul,
    Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal w'.asIdeal w.ne_bot, mul_neg]

section Constants

private lemma w958919 {K A Ω : Type*} [Field K] [Field A] [Field Ω] [Algebra K A]
    [Algebra A Ω] [Algebra K Ω] [IsScalarTower K A Ω]
    (hK : ∀ x : A, IsIntegral K x → x ∈ Set.range (algebraMap K A)) (β : Ω) (hβ : IsIntegral K β) :
    (minpoly A β).natDegree = (minpoly K β).natDegree := by
  have w393177 : IsIntegral A β := hβ.tower_top
  have hdvd : minpoly A β ∣ (minpoly K β).map (algebraMap K A) :=
    minpoly.dvd A β (by rw [Polynomial.aeval_map_algebraMap, minpoly.aeval])
  have hlift : minpoly A β ∈ Polynomial.lifts (algebraMap K A) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun i => hK _
      (Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hβ) (minpoly.monic w393177) hdvd i)
  obtain ⟨q, hq, w577688, w368399⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlift (minpoly.monic w393177)
  have w190203 : Polynomial.aeval β q = 0 := by
    rw [← Polynomial.aeval_map_algebraMap A, hq, minpoly.aeval]
  apply le_antisymm
  · calc (minpoly A β).natDegree ≤ ((minpoly K β).map (algebraMap K A)).natDegree :=
          Polynomial.natDegree_le_of_dvd hdvd ((minpoly.monic hβ).map _).ne_zero
      _ = (minpoly K β).natDegree := Polynomial.natDegree_map _
  · rw [← w577688]
    exact Polynomial.natDegree_le_natDegree (minpoly.min K β w368399 w190203)

theorem w144675 {K E F : Type} [Field K] [CharZero K] [Field E] [Algebra K E]
    [Field F] [Algebra K F] [FiniteDimensional K F]
    (hK : ∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) :
    IsField (TensorProduct K E F) := by
  refine IntermediateField.LinearDisjoint.isField_of_forall K E F fun Ω _ _ fa fb => ?_
  let pb := Field.powerBasisOfFiniteOfSeparable K F
  set β := fb pb.gen
  have hβ : IsIntegral K β := (pb.isIntegral_gen).map fb
  have hKA : ∀ x : fa.fieldRange, IsIntegral K x → x ∈ Set.range (algebraMap K fa.fieldRange) := by
    rintro ⟨x, y, rfl⟩ hx
    have hy : IsIntegral K y := by
      rw [← isIntegral_algHom_iff fa fa.injective]
      exact (isIntegral_algHom_iff fa.fieldRange.val (RingHom.injective _)).mpr hx
    obtain ⟨c, rfl⟩ := hK y hy
    exact ⟨c, Subtype.ext (by simp)⟩
  have w795580 := w958919 (A := fa.fieldRange) hKA β hβ
  have w159613 : minpoly K β = minpoly K pb.gen := minpoly.algHom_eq fb fb.injective pb.gen
  rw [w159613, pb.natDegree_minpoly] at w795580
  have hli : LinearIndependent fa.fieldRange fun i : Fin pb.dim => β ^ (i : ℕ) :=
    (linearIndependent_pow β).comp (Fin.cast w795580.symm) (Fin.cast_injective _)
  refine IntermediateField.LinearDisjoint.of_basis_right
    (pb.basis.map (AlgEquiv.ofInjectiveField fb).toLinearEquiv) ?_
  convert hli using 1
  ext i
  change ((AlgEquiv.ofInjectiveField fb (pb.basis i) : fb.fieldRange) : Ω) = β ^ (i : ℕ)
  rw [PowerBasis.coe_basis]
  exact map_pow fb _ _

end Constants

theorem w950644 {R S : Type*} [CommRing R] [Semiring S] [Nontrivial S] (h : IsField R)
    (f : R →+* S) : Function.Injective f := by
  let _ : Field R := h.toField
  exact f.injective


private lemma w627452 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    [Algebra A B] (v : HeightOneSpectrum (𝓞 A)) (Q : HeightOneSpectrum (𝓞 B))
    (h : Q.asIdeal.under (𝓞 A) = v.asIdeal) (c : A) :
    Q.valuation B (algebraMap A B c) < 1 ↔ v.valuation A c < 1 := by
  have : Q.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  rw [← HeightOneSpectrum.valuation_liesOver B v Q c]
  exact pow_lt_one_iff (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver Q.asIdeal v.ne_bot)

private lemma w235388 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    [Algebra A B] (v : HeightOneSpectrum (𝓞 A)) (Q : HeightOneSpectrum (𝓞 B)) (h : w886516 v Q) :
    Q.asIdeal.under (𝓞 A) = v.asIdeal := by
  ext x
  rw [Ideal.under, Ideal.mem_comap, ← HeightOneSpectrum.intValuation_lt_one_iff_mem,
    ← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := B),
    ← HeightOneSpectrum.valuation_of_algebraMap (K := A)]
  exact h x

private lemma w369123 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    (f : A →+* B) (v : HeightOneSpectrum (𝓞 A)) (Q : HeightOneSpectrum (𝓞 B))
    (h : ∀ x : 𝓞 A, RingOfIntegers.mapRingHom f x ∈ Q.asIdeal ↔ x ∈ v.asIdeal) (c : A) :
    Q.valuation B (f c) < 1 ↔ v.valuation A c < 1 := by
  let _ : Algebra A B := f.toAlgebra
  exact w627452 v Q (Ideal.ext h) c

private lemma w149302 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    (f : A →+* B) (v : HeightOneSpectrum (𝓞 A)) (Q : HeightOneSpectrum (𝓞 B))
    (h : ∀ x : 𝓞 A, RingOfIntegers.mapRingHom f x ∈ Q.asIdeal ↔ x ∈ v.asIdeal) :
    ∃ e₀ : ℕ, 0 < e₀ ∧ ∀ c : A, w316878 Q (f c) = e₀ * w316878 v c := by
  let _ : Algebra A B := f.toAlgebra
  exact ⟨Q.asIdeal.ramificationIdx (𝓞 A), Ideal.ramificationIdx_pos Q.asIdeal (𝓞 A),
    w950930 v Q (Ideal.ext h)⟩

private lemma w113811 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    (f : A →+* B) (v : HeightOneSpectrum (𝓞 A)) :
    ∃ Q : HeightOneSpectrum (𝓞 B),
      ∀ x : 𝓞 A, RingOfIntegers.mapRingHom f x ∈ Q.asIdeal ↔ x ∈ v.asIdeal := by
  let _ : Algebra A B := f.toAlgebra
  have := v.isMaximal
  obtain ⟨Q, hQ, w070215⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 B) v.asIdeal
  refine ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, fun x => ?_⟩
  exact (Eq.to_iff (congrArg (x ∈ ·) w070215.over)).symm

theorem w986395 (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
    (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal) {L'' : Type} [Field L''] [NumberField L''] [Algebra K L'']
    (w'' : HeightOneSpectrum (𝓞 L'')) (h₃ : w886516 w w'') :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (ι : L'' →+* F) (ι₂ : L →+* F)
      (w''' : HeightOneSpectrum (𝓞 F)) (e₀ : ℕ),
      (∀ x : K, ι (algebraMap K L'' x) = ι₂ (algebraMap K L x)) ∧
      (∀ c : L, w'''.valuation F (ι₂ c) < 1 ↔ w'.valuation L c < 1) ∧
      0 < e₀ ∧ ∀ c : L'', w316878 w''' (ι c) = e₀ * w316878 w'' c := by
  classical
  have : FiniteDimensional K L'' := Module.Finite.of_restrictScalars_finite ℚ K L''
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  let i₁ : L'' →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let i₂ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have : FiniteDimensional K i₁.fieldRange :=
    (AlgEquiv.ofInjectiveField i₁).toLinearEquiv.finiteDimensional
  have : FiniteDimensional K i₂.fieldRange :=
    (AlgEquiv.ofInjectiveField i₂).toLinearEquiv.finiteDimensional
  let S : IntermediateField K (AlgebraicClosure K) := i₁.fieldRange ⊔ i₂.fieldRange
  let N : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K S (AlgebraicClosure K)
  have : FiniteDimensional K N := inferInstance
  have : IsGalois K N := inferInstance
  have : NumberField N := NumberField.of_module_finite K N
  have w910496 : i₁.fieldRange ≤ N := le_sup_left.trans (IntermediateField.le_normalClosure S)
  have w021215 : i₂.fieldRange ≤ N := le_sup_right.trans (IntermediateField.le_normalClosure S)
  let j₁ : L'' →ₐ[K] N := (IntermediateField.inclusion w910496).comp (AlgEquiv.ofInjectiveField i₁).toAlgHom
  let j₂ : L →ₐ[K] N := (IntermediateField.inclusion w021215).comp (AlgEquiv.ofInjectiveField i₂).toAlgHom
  obtain ⟨Q, hQ⟩ := w113811 j₁.toRingHom w''
  obtain ⟨Q₁, hQ₁⟩ := w113811 j₂.toRingHom w'
  have hw'' := w235388 w w'' h₃
  have w662433 : Q.asIdeal.LiesOver w.asIdeal := ⟨by
    ext x
    rw [← hw'', Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, ← hQ]
    convert Iff.rfl using 2
    exact RingOfIntegers.ext (j₁.commutes (x : K)).symm⟩
  have w703844 : Q₁.asIdeal.LiesOver w.asIdeal := ⟨by
    ext x
    rw [← hw, Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, ← hQ₁]
    convert Iff.rfl using 2
    exact RingOfIntegers.ext (j₂.commutes (x : K)).symm⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup w.asIdeal Q₁.asIdeal Q.asIdeal (N ≃ₐ[K] N)
  let ι₂ : L →+* N := (σ : N →+* N).comp j₂.toRingHom
  obtain ⟨e₀, he₀, w472461⟩ := w149302 j₁.toRingHom w'' Q hQ
  refine ⟨N, inferInstance, inferInstance, j₁.toRingHom, ι₂, Q, e₀, fun x => ?_,
    w369123 ι₂ w' Q fun x => ?_, he₀, w472461⟩
  · simp [ι₂, j₁.commutes, j₂.commutes]
  · rw [← hσ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hQ₁ x]
    convert Iff.rfl using 2
    refine RingOfIntegers.ext ?_
    change j₂ (x : L) = σ⁻¹ • σ (j₂ (x : L))
    rw [AlgEquiv.smul_def, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

private lemma w761877 {R₀ A₀ B₀ : Type} [Field R₀] [CharZero R₀] [Field A₀]
    [Algebra R₀ A₀] [FiniteDimensional R₀ A₀] [Field B₀] [Algebra R₀ B₀]
    (hK : ∀ x : B₀, IsIntegral R₀ x → x ∈ Set.range (algebraMap R₀ B₀)) :
    IsField (TensorProduct R₀ A₀ B₀) :=
  (Algebra.TensorProduct.comm R₀ A₀ B₀).toMulEquiv.isField (w144675 hK)

private lemma w155969 {R₀ A₀ B₀ M₀ : Type} [Field R₀] [CharZero R₀] [Field A₀]
    [Algebra R₀ A₀] [FiniteDimensional R₀ A₀] [Field B₀] [Algebra R₀ B₀] [Field M₀] [Algebra R₀ M₀]
    (hK : ∀ x : B₀, IsIntegral R₀ x → x ∈ Set.range (algebraMap R₀ B₀)) (f : A₀ →ₐ[R₀] M₀)
    (g : B₀ →ₐ[R₀] M₀) (h : Subfield.closure (Set.range f ∪ Set.range g) = ⊤) :
    Function.Bijective (Algebra.TensorProduct.productMap f g) := by
  have hF := w761877 (A₀ := A₀) hK
  refine ⟨w950644 hF (Algebra.TensorProduct.productMap f g).toRingHom, ?_⟩
  let S : Subfield M₀ :=
    { (Algebra.TensorProduct.productMap f g).range.toSubring with
      inv_mem' := by
        rintro _ ⟨x, rfl⟩
        by_cases hx : x = 0
        · exact ⟨0, by simp [hx]⟩
        obtain ⟨y, hy⟩ := hF.mul_inv_cancel hx
        refine ⟨y, ?_⟩
        change Algebra.TensorProduct.productMap f g y = (Algebra.TensorProduct.productMap f g x)⁻¹
        refine (eq_inv_of_mul_eq_one_right ?_)
        rw [← map_mul, hy, map_one] }
  have hS : Subfield.closure (Set.range f ∪ Set.range g) ≤ S := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨a, rfl⟩
      exact ⟨a ⊗ₜ 1, Algebra.TensorProduct.productMap_left_apply f g a⟩
    · rintro _ ⟨b, rfl⟩
      exact ⟨1 ⊗ₜ b, Algebra.TensorProduct.productMap_right_apply f g b⟩
  rw [h] at hS
  intro y
  exact hS (Subfield.mem_top y)

theorem w753737 {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E')
    (hφ : w765773 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    (hK : ∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E))
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    (h₂ : IntermediateField.adjoin L'' (Set.range (algebraMap E K'')) = ⊤)
    {F : Type} [Field F] [NumberField F] (ι : L'' →+* F) (ι₂ : L →+* F)
    (hι : ∀ x : K, ι (algebraMap K L'' x) = ι₂ (algebraMap K L x)) :
    letI : Algebra L F := ι₂.toAlgebra
    ∃ (w364360 : Type) (_ : Field w364360) (_ : Algebra L w364360) (_ : Algebra F w364360) (_ : Algebra E' w364360)
      (_ : IsScalarTower L F w364360) (_ : IsScalarTower L E' w364360) (κ : K'' →+* w364360),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L E' w364360)
        (IsScalarTower.toAlgHom L F w364360)) ∧
      IntermediateField.adjoin F (Set.range (algebraMap E' w364360)) = ⊤ ∧
      (∀ x : E, κ (algebraMap E K'' x) = algebraMap E' w364360 (φ x)) ∧
      (∀ x : L'', κ (algebraMap L'' K'' x) = algebraMap F w364360 (ι x)) := by
  let : Algebra L F := ι₂.toAlgebra
  let : Algebra K F := (ι₂.comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have : FiniteDimensional K L'' := Module.Finite.of_restrictScalars_finite ℚ K L''
  let : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φK : E →ₐ[K] E' :=
    { φ with
      commutes' := fun x => by
        change φ (algebraMap K E x) = algebraMap L E' (algebraMap K L x)
        rw [← RingHom.comp_apply φ, hφ.1, RingHom.comp_apply] }
  have hP := w155969 hK (IsScalarTower.toAlgHom K L E') φK hφ.2.2
  let P := RingEquiv.ofBijective
    (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K L E') φK) hP
  have w899451 : Subfield.closure (Set.range (IsScalarTower.toAlgHom K L'' K'') ∪
      Set.range (IsScalarTower.toAlgHom K E K'')) = ⊤ := by
    have := congrArg IntermediateField.toSubfield h₂
    rwa [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield] at this
  have hQ := w155969 hK (IsScalarTower.toAlgHom K L'' K'')
    (IsScalarTower.toAlgHom K E K'') w899451
  let Q := RingEquiv.ofBijective
    (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K L'' K'')
      (IsScalarTower.toAlgHom K E K'')) hQ
  have hT : IsField (TensorProduct K F E) := w761877 hK
  have hPL (l : L) : P.symm (algebraMap L E' l) = l ⊗ₜ 1 :=
    P.symm_apply_eq.mpr
      (Algebra.TensorProduct.productMap_left_apply (IsScalarTower.toAlgHom K L E') φK l).symm
  have w647901 (x : E) : P.symm (φ x) = 1 ⊗ₜ x :=
    P.symm_apply_eq.mpr (Algebra.TensorProduct.productMap_right_apply _ φK x).symm
  let eL : E' ≃ₐ[L] TensorProduct K L E := AlgEquiv.ofRingEquiv (f := P.symm) fun l => by
    rw [hPL, Algebra.TensorProduct.algebraMap_apply]
    rfl
  have w630466 : IsField (TensorProduct L E' F) :=
    ((Algebra.TensorProduct.comm L E' F).trans ((Algebra.TensorProduct.congr AlgEquiv.refl eL).trans
      (Algebra.TensorProduct.cancelBaseChange K L L F E))).toMulEquiv.isField hT
  let w974334 : L →ₐ[K] F := { ι₂ with commutes' := fun _ => rfl }
  let ιK : L'' →ₐ[K] F := { ι with commutes' := fun x => hι x }
  let ψ : E' →+* TensorProduct K F E :=
    (Algebra.TensorProduct.map w974334 (AlgHom.id K E)).toRingHom.comp P.symm.toRingHom
  let κ : K'' →+* TensorProduct K F E :=
    (Algebra.TensorProduct.map ιK (AlgHom.id K E)).toRingHom.comp Q.symm.toRingHom
  have hψφ (x : E) : ψ (φ x) = 1 ⊗ₜ x := by
    change Algebra.TensorProduct.map w974334 (AlgHom.id K E) (P.symm (φ x)) = _
    rw [w647901, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  have w226897 (l : L) : ψ (algebraMap L E' l) = ι₂ l ⊗ₜ 1 := by
    change Algebra.TensorProduct.map w974334 (AlgHom.id K E) (P.symm (algebraMap L E' l)) = _
    rw [hPL, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have w015511 (x : E) : Q.symm (algebraMap E K'' x) = 1 ⊗ₜ x :=
    Q.symm_apply_eq.mpr (Algebra.TensorProduct.productMap_right_apply
      (IsScalarTower.toAlgHom K L'' K'') (IsScalarTower.toAlgHom K E K'') x).symm
  have w928854 (x : L'') : Q.symm (algebraMap L'' K'' x) = x ⊗ₜ 1 :=
    Q.symm_apply_eq.mpr (Algebra.TensorProduct.productMap_left_apply
      (IsScalarTower.toAlgHom K L'' K'') (IsScalarTower.toAlgHom K E K'') x).symm
  let w796585 : F →+* TensorProduct K F E := Algebra.TensorProduct.includeLeftRingHom
  let : Field (TensorProduct K F E) := hT.toField
  let w768789 : Algebra F (TensorProduct K F E) := w796585.toAlgebra
  let iL : Algebra L (TensorProduct K F E) := (w796585.comp ι₂).toAlgebra
  let w680519 : Algebra E' (TensorProduct K F E) := ψ.toAlgebra
  refine ⟨TensorProduct K F E, inferInstance, iL, w768789, w680519,
    IsScalarTower.of_algebraMap_eq fun _ => rfl,
    IsScalarTower.of_algebraMap_eq fun l => ?_, κ,
    w950644 w630466 (AlgHom.toRingHom _), ?_, fun x => ?_, fun x => ?_⟩
  · change ι₂ l ⊗ₜ 1 = ψ (algebraMap L E' l)
    rw [w226897]
  · rw [eq_top_iff]
    rintro x -
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul f e =>
      have h : f ⊗ₜ[K] e =
          algebraMap F (TensorProduct K F E) f * algebraMap E' (TensorProduct K F E) (φ e) := by
        change f ⊗ₜ[K] e = (f ⊗ₜ[K] (1 : E)) * ψ (φ e)
        rw [hψφ, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h]
      exact mul_mem (IntermediateField.algebraMap_mem _ f)
        (IntermediateField.subset_adjoin _ _ ⟨φ e, rfl⟩)
    | add x y hx hy => exact add_mem hx hy
  · change Algebra.TensorProduct.map ιK (AlgHom.id K E) (Q.symm (algebraMap E K'' x)) = ψ (φ x)
    rw [w015511, hψφ, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  · change Algebra.TensorProduct.map ιK (AlgHom.id K E) (Q.symm (algebraMap L'' K'' x)) = ι x ⊗ₜ 1
    rw [w928854, Algebra.TensorProduct.map_tmul, map_one]
    rfl

end w439130.w611278.w304846
