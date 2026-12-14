module
public import P.M20275
public import P.M53428
public import P.M58742
public import P.M49450

@[expose] public section

namespace w387988.v622112

open w387988 w351061 NumberField Module Matrix
open scoped MatrixGroups Classical

private theorem w821853 {R S A B : Type} [CommRing R] [CommRing S] [Field A] [Field B]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] {V : WeierstrassCurve R} (f : A →ₐ[S] B)
    (P : (V.baseChange A).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := V) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact (map_one f).symm
  | some h => rfl

private theorem w373640 {R S A : Type} [CommRing R] [CommRing S] [Field A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] {V : WeierstrassCurve R}
    (f : A →ₐ[S] A) (hf : ∀ x, f x = x) (P : (V.baseChange A).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map (W' := V) f P = P := by
  cases P with
  | zero => rfl
  | some h => simp only [WeierstrassCurve.Affine.Point.map_some, hf]

private theorem w337750 (w170526 : w954536) {L : Type} [Field L]
    {A B : WeierstrassCurve L} {C : WeierstrassCurve.VariableChange L} (h : C • A = B) :
    ∃ ψ : B.toAffine.Point ≃+ A.toAffine.Point, ∀ P, P ≠ 0 →
      (ψ P).xRep 0 = (C.u : L) ^ 2 * P.xRep 0 + C.r := by
  subst h
  exact w170526 L A C

private theorem w048920 {L : Type} [Field L] (E : WeierstrassCurve L) [E.IsElliptic] :
    w420111 E = E.j := by
  rw [WeierstrassCurve.j_eq, w420111, div_eq_inv_mul]

private theorem w381707 {L M : Type} [Field L] [Field M] (E : WeierstrassCurve L) (f : L →+* M) :
    w420111 (E.map f) = f (w420111 E) := by
  simp only [w420111, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem w324222 (w170526 : w954536) {K F : Type} [Field K]
    [Field F] [CharZero K] [Algebra K F] [FiniteDimensional K F] {p : ℕ} [Fact p.Prime]
    {V : WeierstrassCurve K} {W : WeierstrassCurve F} (hV : V.Δ ≠ 0) (hW : W.Δ ≠ 0)
    (hj : algebraMap K F (w420111 V) = w420111 W) (w095346 : w420111 W ≠ 0) (hj₁ : w420111 W ≠ 1728)
    {w951878 : (Fin 2 → ZMod p) →+ w316265 V} (w654133 : w900482 V p w951878) :
    ∃ (w638097 : (Fin 2 → ZMod p) →+ w316265 W) (w706962 : w900482 W p w638097)
      (ρ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)),
      ((w951080 w654133).comp ρ).range.relIndex (w951080 w654133).range ≤ finrank K F ∧
        ∀ σ, w951080 w654133 (ρ σ) = w951080 w706962 σ ∨ w951080 w654133 (ρ σ) = -w951080 w706962 σ := by
  obtain ⟨ι, ρ, w100184, w150613, hρ⟩ := w502047 K F
  have w691811 : (V.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure F)).injective).mpr hV
  have w432650 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr hW
  have w643706 : w420111 (V.baseChange (AlgebraicClosure F)) = w420111 (W.baseChange (AlgebraicClosure F)) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, w381707, w381707, ← hj,
      ← IsScalarTower.algebraMap_apply]
  have : (V.baseChange (AlgebraicClosure F)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr w691811⟩
  have : (W.baseChange (AlgebraicClosure F)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr w432650⟩
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (V.baseChange (AlgebraicClosure F))
    (W.baseChange (AlgebraicClosure F)) (by rw [← w048920, ← w048920, w643706])
  obtain ⟨ψ, hψ⟩ := w337750 w170526 hC
  let w255906 : w316265 V →+ (V.baseChange (AlgebraicClosure F)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := V) (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
  have w226098 : Function.Injective w255906 := WeierstrassCurve.Affine.Point.map_injective _
  have w707948 : Function.Surjective w255906 := fun Q ↦
    ⟨WeierstrassCurve.Affine.Point.map (W' := V) (ι.symm : AlgebraicClosure F →ₐ[K] AlgebraicClosure K) Q, by
      simp only [w255906]
      rw [WeierstrassCurve.Affine.Point.map_map]
      exact w373640 _ (fun x ↦ by simp) Q⟩
  let w638097 : (Fin 2 → ZMod p) →+ w316265 W := ψ.symm.toAddMonoidHom.comp (w255906.comp w951878)
  have w706962 : w900482 W p w638097 := by
    refine ⟨ψ.symm.injective.comp (w226098.comp w654133.1), fun T hT ↦ ?_⟩
    obtain ⟨Q, hQ⟩ := w707948 (ψ T)
    have hQp : p • Q = 0 := w226098 (by rw [map_nsmul, hQ, ← map_nsmul, hT, map_zero, map_zero])
    obtain ⟨v, rfl⟩ := w654133.2 Q hQp
    exact ⟨v, by simp [w638097, hQ]⟩
  refine ⟨w638097, w706962, ρ, ?_, fun σ ↦ ?_⟩
  · rw [MonoidHom.range_comp, (w951080 w654133).range_eq_map, Subgroup.relIndex_map_map, top_sup_eq,
      Subgroup.relIndex_top_right]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero w150613) (Subgroup.index_dvd_of_le le_sup_left)).trans hρ
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have w436931 : w420111 (W.baseChange (AlgebraicClosure F)) = algebraMap F (AlgebraicClosure F) (w420111 W) :=
    w381707 W _
  have hc₄ : (V.baseChange (AlgebraicClosure F)).c₄ ≠ 0 := fun h ↦ w095346 <|
    (algebraMap F (AlgebraicClosure F)).injective <| by rw [← w436931, ← w643706, w420111, h, map_zero]; simp
  have w857313 : (V.baseChange (AlgebraicClosure F)).c₆ ≠ 0 := fun h ↦ hj₁ <|
    (algebraMap F (AlgebraicClosure F)).injective <| by
      have hrel := (V.baseChange (AlgebraicClosure F)).c_relation
      rw [h] at hrel
      rw [← w436931, ← w643706, w420111, map_ofNat, div_eq_iff w691811]
      linear_combination -hrel
  have w994122 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (C.u : AlgebraicClosure F) ^ 2 = (C.u : AlgebraicClosure F) ^ 2 ∧ σ C.r = C.r := by
    intro σ
    have w194465 : (V.baseChange (AlgebraicClosure F)).map (σ : AlgebraicClosure F →+* AlgebraicClosure F) =
        V.baseChange (AlgebraicClosure F) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp [IsScalarTower.algebraMap_apply K F (AlgebraicClosure F)]
    have w485397 : (W.baseChange (AlgebraicClosure F)).map (σ : AlgebraicClosure F →+* AlgebraicClosure F) =
        W.baseChange (AlgebraicClosure F) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp
    have hC' : C.map (σ : AlgebraicClosure F →+* AlgebraicClosure F) • V.baseChange (AlgebraicClosure F) =
        W.baseChange (AlgebraicClosure F) := by
      rw [← w194465, WeierstrassCurve.map_variableChange, hC, w485397]
    exact w476047 hc₄ w857313 hC hC'
  let w273112 : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → (AlgebraicClosure F →ₐ[K] AlgebraicClosure F) :=
    fun σ ↦ (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).restrictScalars K
  have hA : ∀ σ Q, w255906 (w465311 V (ρ σ) Q) = WeierstrassCurve.Affine.Point.map (W' := V) (w273112 σ) (w255906 Q) := by
    intro σ Q
    have h : (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F).comp
        ((ρ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) =
        (w273112 σ).comp (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) :=
      AlgHom.ext (w100184 σ)
    simp only [w255906, w465311, WeierstrassCurve.Affine.Point.map_map, h]
  have hB : ∀ σ R, w465311 W σ (ψ.symm R) = ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (w273112 σ) R) ∨
      w465311 W σ (ψ.symm R) = -ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (w273112 σ) R) := by
    intro σ R
    obtain ⟨hu, hr⟩ := w994122 σ
    rcases eq_or_ne R 0 with rfl | hR
    · left
      simp only [map_zero]
    have hS : ψ.symm R ≠ 0 := (map_ne_zero_iff _ ψ.symm.injective).mpr hR
    have hT : ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (w273112 σ) R) ≠ 0 :=
      (map_ne_zero_iff _ ψ.symm.injective).mpr
        ((map_ne_zero_iff _ (WeierstrassCurve.Affine.Point.map_injective _)).mpr hR)
    have w044020 : w465311 W σ (ψ.symm R) ≠ 0 :=
      (map_ne_zero_iff _ (WeierstrassCurve.Affine.Point.map_injective _)).mpr hS
    refine w345879 w044020 hT ?_
    have h1 := hψ _ hT
    have h2 := hψ _ hS
    rw [ψ.apply_symm_apply, w821853] at h1
    rw [ψ.apply_symm_apply] at h2
    rw [h2] at h1
    have w407711 : (C.u : AlgebraicClosure F) ^ 2 ≠ 0 := pow_ne_zero _ C.u.ne_zero
    show (WeierstrassCurve.Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)
      (ψ.symm R)).xRep 0 = _
    rw [w821853]
    refine mul_left_cancel₀ w407711 ?_
    simp only [w273112, AlgHom.coe_restrictScalars', map_add, map_mul, map_pow, AlgEquiv.coe_toAlgHom] at h1 ⊢
    linear_combination h1 - (σ ((ψ.symm R).xRep 0)) * hu - hr
  have key : ∀ v, w465311 W σ (w638097 v) = w638097 ((w951080 w654133 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) ∨
      w465311 W σ (w638097 v) = -w638097 ((w951080 w654133 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) := by
    intro v
    have h : w638097 ((w951080 w654133 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) =
        ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (w273112 σ) (w255906 (w951878 v))) := by
      simp only [w638097, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        ← w342285, hA]
    rw [h]
    exact hB σ (w255906 (w951878 v))
  rcases w528332 ((w465311 W σ).comp w638097)
      (w638097.comp (Matrix.mulVecLin (w951080 w654133 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p))).toAddMonoidHom)
      key with h | h
  · left
    exact (w885260 w706962 fun v ↦ DFunLike.congr_fun h v).symm
  · right
    rw [w885260 w706962 (g := -w951080 w654133 (ρ σ)) fun v ↦ ?_, neg_neg]
    rw [Units.val_neg, Matrix.neg_mulVec, map_neg]
    exact DFunLike.congr_fun h v

end w387988.v622112
