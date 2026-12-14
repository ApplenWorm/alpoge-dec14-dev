import Statements.ShafarevichVarieties
import P.M78656

namespace w836680

theorem w685450 :
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @_root_.w341306.subst ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @_root_.w341306.w063834.v966035 ∧
    @ShafarevichVarieties.BirationalTypes.Regular = @_root_.GT.v703907 ∧
    @ShafarevichVarieties.BirationalTypes.GeneralType = @_root_.GT.w909576 ∧
    @ShafarevichVarieties.ProjectiveVarieties.IsSaturated = @_root_.w675311.v795985 ∧
    @ShafarevichVarieties.ProjectiveVarieties.tangent = @_root_.w675311.v466447 ∧
    @ShafarevichVarieties.ProjectiveVarieties.move = @_root_.w675311.move ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.IsFunctionField = @_root_.w675311.w785506.w199692 ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.Birational = @_root_.w675311.w785506.v405209 ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.Smooth = @_root_.w675311.w335229.v374654 ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.GoodOutside = @_root_.w675311.w335229.w774226 ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Local = @_root_.w675311.w124916.v349236 ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.SameModel = @_root_.w675311.w124916.w590309 ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Generate = @_root_.w675311.w124916.w363542 ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Isomorphic = @_root_.w675311.w124916.w926949 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem w029661 {N : ℕ} {A : Type} [CommRing A] (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) :
    ShafarevichVarieties.ProjectiveVarieties.SmoothCase.IsSmooth n I ↔ _root_.w675311.w403748.w755449 n I :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem w716942 {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.FieldCase.IsGeneral n d I ↔ _root_.w675311.w335229.w692003 n d I :=
  and_congr (w029661 n I) Iff.rfl

theorem w143099 {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsCanonicallyPolarised n d I ↔ _root_.w675311.w124916.w329193 n d I :=
  and_congr (w029661 n I) Iff.rfl

theorem w711183 {N : ℕ} {K : Type} [Field K] (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsMinimalSurface d I ↔ _root_.w675311.w124916.w039790 d I :=
  and_congr (w716942 2 d I) Iff.rfl

theorem w596304 {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsRigid n d I ↔ _root_.w675311.w124916.w833705 n d I :=
  or_congr (w143099 n d I) (and_congr Iff.rfl (w711183 d I))

theorem w981896 : ShafarevichVarieties.ProjectiveVarieties.GeneralCase.General ↔ _root_.w675311.w300371.w206673 := by
  constructor
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    exact ⟨fun I hI => h1 I ((w716942 n d I).2 hI), ⟨T, hT, fun I hI => h2 I ((w716942 n d I).2 hI)⟩,
      T', hT', fun I hI => h3 I ((w596304 n d I).2 hI)⟩
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    exact ⟨fun I hI => h1 I ((w716942 n d I).1 hI), ⟨T, hT, fun I hI => h2 I ((w716942 n d I).1 hI)⟩,
      T', hT', fun I hI => h3 I ((w596304 n d I).1 hI)⟩

theorem iff : ShafarevichVarieties.Varieties ↔ (type_of% @w685619.w705080) :=
  w981896

theorem w765667 : ShafarevichVarieties.Varieties :=
  iff.2 w685619.w705080

end w836680
