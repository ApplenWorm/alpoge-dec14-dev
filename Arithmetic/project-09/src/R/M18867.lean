import Mathlib
import R.M64701
import R.M86477
import R.M73430
import R.M20159
import R.M31313

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace w947660

namespace w367756

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {w453090 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType w453090]
  {S : w534533 k Y w864074} {S' : w534533 k' Y' w453090}

private theorem w482999 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    I.map f = Scheme.Hom.ker (I.subschemeι ≫ f) := rfl

theorem w875593 (F : w367756 S S') (j : ℕ) (hj : j < S'.v725453) :
    S'.w277288 j =
      (S.w277288 (F.reindex j)).comap (F.w012863 j hj.le) := by
  have h1 : S'.w558126 j
      = (S.w558126 (F.reindex j)).comap (F.w679184 j hj.le) := F.center_eq j hj
  have h2 : F.w012863 j hj.le ≫ S.w440371 (F.reindex j)
      = S'.w440371 j ≫ F.w679184 j hj.le := F.w369690 j hj.le
  calc S'.w277288 j = (S'.w558126 j).comap (S'.w440371 j) := rfl
    _ = ((S.w558126 (F.reindex j)).comap (F.w679184 j hj.le)).comap (S'.w440371 j) := by
        rw [h1]
    _ = (S.w558126 (F.reindex j)).comap (S'.w440371 j ≫ F.w679184 j hj.le) := by
        simp [Scheme.IdealSheafData.comap_comp]
    _ = (S.w558126 (F.reindex j)).comap
          (F.w012863 j hj.le ≫ S.w440371 (F.reindex j)) := by rw [h2]
    _ = ((S.w558126 (F.reindex j)).comap (S.w440371 (F.reindex j))).comap
          (F.w012863 j hj.le) := by simp [Scheme.IdealSheafData.comap_comp]
    _ = (S.w277288 (F.reindex j)).comap (F.w012863 j hj.le) := rfl

theorem w401874 (F : w367756 S S') (j : ℕ) (hj : j < S'.v725453) :
    S'.w531818 j =
      (S.w531818 (F.reindex j)).comap (F.w012863 j hj.le) := by
  have w947021 : AlgebraicGeometry.Flat (F.w012863 j hj.le) := F.w921367 j hj.le
  have w482465 : TopologicalSpace.NoetherianSpace ↥(S.w917469 (F.reindex j)) :=
    S.w845133 (F.reindex j) (F.w187265 hj.le)
  have hqc : AlgebraicGeometry.QuasiCompact (S.w893339 (F.reindex j)).ι :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hpb : IsPullback (F.w012863 j hj.le ∣_ S.w893339 (F.reindex j))
      ((F.w012863 j hj.le ⁻¹ᵁ S.w893339 (F.reindex j)).ι)
      (S.w893339 (F.reindex j)).ι (F.w012863 j hj.le) :=
    AlgebraicGeometry.isPullback_morphismRestrict _ _
  have key := w917291 hpb
      ((S.w277288 (F.reindex j)).comap (S.w893339 (F.reindex j)).ι)
  have htrace : S'.w277288 j
      = (S.w277288 (F.reindex j)).comap (F.w012863 j hj.le) :=
    F.w875593 j hj
  have hcomap :
      ((S.w277288 (F.reindex j)).comap (S.w893339 (F.reindex j)).ι).comap
          (F.w012863 j hj.le ∣_ S.w893339 (F.reindex j))
        = (S'.w277288 j).comap
            ((F.w012863 j hj.le ⁻¹ᵁ S.w893339 (F.reindex j)).ι) := by
    rw [htrace, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hpb.w]
  rw [S'.w007188 j, S.w007188 (F.reindex j),
    ← w482999 (S'.w893339 j).ι, ← w482999 (S.w893339 (F.reindex j)).ι,
    F.w128251 j hj, key, hcomap]

end w367756

end w947660

end
