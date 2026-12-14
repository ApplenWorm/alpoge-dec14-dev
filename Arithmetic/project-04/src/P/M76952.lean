module
public import P.M48646

@[expose] public section

namespace w387988.w875162.w044109

open w351061 Module Matrix WeierstrassCurve
open scoped Classical

variable {F : Type} [Field F]

private lemma w995339 {K : Type} [Field K] {C : WeierstrassCurve K} {x y x' y' : K}
    (h : C.toAffine.Nonsingular x y) (h' : C.toAffine.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    Affine.Point.some x y h = Affine.Point.some x' y' h' := by
  subst hx hy
  rfl

private lemma w644353 [Algebra F v864631] (W : WeierstrassCurve F)
    (σ : v864631 ≃ₐ[ℚ] v864631) (w571368 : v864631 ≃ₐ[F] v864631) (hσ : ∀ x, w571368 x = σ x)
    (P : (W.baseChange v864631).toAffine.Point) :
    w493229 σ P (Affine.Point.map (W' := W) (w571368 : v864631 →ₐ[F] v864631) P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rw [Affine.Point.map_some]
    have H := (Affine.baseChange_nonsingular (W := W.toAffine)
      (f := (w571368 : v864631 →ₐ[F] v864631)) w571368.injective x y).mpr hxy
    exact Or.inr ⟨x, y, hxy, by simpa [hσ] using H, rfl, w995339 _ _ (by simp [hσ]) (by simp [hσ])⟩

private lemma v738331 {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (τ : K ≃ₐ[F] L) (P : (W.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := W) (τ.symm : L →ₐ[F] K) (Affine.Point.map (W' := W) (τ : K →ₐ[F] L) P) =
      P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · exact w995339 _ _ (by simp) (by simp)

private lemma w443446 {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (τ : K ≃ₐ[F] L) (σ₀ : K ≃ₐ[F] K) (w571368 : L ≃ₐ[F] L)
    (h : ((τ : K →ₐ[F] L).comp (σ₀ : K →ₐ[F] K)).comp (τ.symm : L →ₐ[F] K) = w571368)
    (P : (W.baseChange L).toAffine.Point) :
    Affine.Point.map (W' := W) (τ : K →ₐ[F] L) (Affine.Point.map (W' := W) (σ₀ : K →ₐ[F] K)
      (Affine.Point.map (W' := W) (τ.symm : L →ₐ[F] K) P)) =
      Affine.Point.map (W' := W) (w571368 : L →ₐ[F] L) P := by
  rw [Affine.Point.map_map, Affine.Point.map_map, h]

private lemma w510751 [NumberField F] [Algebra F v864631]
    [IsScalarTower ℚ F v864631] (L : IntermediateField F v864631) [FiniteDimensional F L] :
    FiniteDimensional ℚ (L.restrictScalars ℚ) ∧
      finrank ℚ (L.restrictScalars ℚ) = finrank ℚ F * finrank F L := by
  let φ : L.restrictScalars ℚ ≃ₗ[ℚ] L :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  exact ⟨φ.symm.finiteDimensional, φ.finrank_eq.trans (Module.finrank_mul_finrank ℚ F L).symm⟩

theorem w908189 : w803313 := by
  intro w201916 F _ _ ι W p _ e hp he w477261 w619423
  let _ : Algebra F v864631 := ι.toAlgebra
  have : IsScalarTower ℚ F v864631 := IsScalarTower.of_algebraMap_eq fun q => by simp
  have : Algebra.IsAlgebraic F v864631 :=
    Algebra.IsAlgebraic.extendScalars (algebraMap ℚ F).injective
  have : IsAlgClosure F v864631 := ⟨IsAlgClosure.isAlgClosed ℚ, inferInstance⟩
  let τ : AlgebraicClosure F ≃ₐ[F] v864631 := IsAlgClosure.equiv F _ _
  let w571642 : (W.map ι).toAffine.Point →+ w316265 W :=
    Affine.Point.map (W' := W) (τ.symm : v864631 →ₐ[F] AlgebraicClosure F)
  let toA : w316265 W →+ (W.map ι).toAffine.Point :=
    Affine.Point.map (W' := W) (τ : AlgebraicClosure F →ₐ[F] v864631)
  have hto : ∀ P : (W.map ι).toAffine.Point, toA (w571642 P) = P := v738331 W τ.symm
  have w723267 : ∀ P, w571642 (toA P) = P := v738331 W τ
  let e₀ : (Fin 2 → ZMod p) →+ w316265 W := w571642.comp e
  have w802162 : w900482 W p e₀ := by
    refine ⟨(Affine.Point.map_injective _).comp he, fun T hT => ?_⟩
    obtain ⟨a, ha⟩ := w477261 (toA T) (by rw [← map_nsmul, hT, map_zero])
    exact ⟨a, show w571642 (e a) = T by rw [ha, w723267]⟩
  obtain ⟨K₀, A, hfd, w795580, hA, hact⟩ := w201916 F W p e₀ hp w802162 w619423
  let L : IntermediateField F v864631 := K₀.map (τ : AlgebraicClosure F →ₐ[F] v864631)
  have hLK : finrank F L = finrank F K₀ :=
    (IntermediateField.equivMap K₀ (τ : AlgebraicClosure F →ₐ[F] v864631)).toLinearEquiv.finrank_eq.symm
  have : FiniteDimensional F L :=
    (IntermediateField.equivMap K₀ (τ : AlgebraicClosure F →ₐ[F] v864631)).toLinearEquiv.finiteDimensional
  obtain ⟨w525555, hrk⟩ := w510751 L
  have hmem : ∀ x ∈ K₀, τ x ∈ L.restrictScalars ℚ := fun x hx =>
    (IntermediateField.mem_restrictScalars ℚ).mpr ⟨x, hx, rfl⟩
  have hι : ∀ t, ι t ∈ L.restrictScalars ℚ := fun t => by
    have h := hmem _ (K₀.algebraMap_mem t)
    rwa [AlgEquiv.commutes] at h
  refine ⟨L.restrictScalars ℚ, A, hι, w525555, ?_, hA, fun σ hσ => ?_⟩
  · rw [hrk, hLK, mul_comm]
    exact Nat.mul_le_mul_right _ w795580
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  let w571368 : v864631 ≃ₐ[F] v864631 :=
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun t => hσ _ (hι t)
  let σ₀ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := (τ.trans w571368).trans τ.symm
  have w645331 : σ₀ ∈ K₀.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have : w571368 (τ x) = τ x := hσ _ (hmem x hx)
    simp [σ₀, this]
  obtain ⟨g, hgA, hgu, hg⟩ := hact σ₀ w645331
  refine ⟨g, hgA, hgu, fun a => ?_⟩
  have h1 : toA (w465311 W σ₀ (w571642 (e a))) = e (a ᵥ* g) := by
    rw [show w465311 W σ₀ (w571642 (e a)) = e₀ (a ᵥ* g) from hg a]
    exact hto _
  have hcomp : ((τ : AlgebraicClosure F →ₐ[F] v864631).comp
      (σ₀ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)).comp (τ.symm : v864631 →ₐ[F] AlgebraicClosure F) =
        (w571368 : v864631 →ₐ[F] v864631) := AlgHom.ext fun x => by simp [σ₀]
  have h2 : toA (w465311 W σ₀ (w571642 (e a))) =
      Affine.Point.map (W' := W) (w571368 : v864631 →ₐ[F] v864631) (e a) :=
    w443446 W τ σ₀ w571368 hcomp (e a)
  rw [← h1, h2]
  exact w644353 W σ w571368 (fun _ => rfl) (e a)

end w387988.w875162.w044109
