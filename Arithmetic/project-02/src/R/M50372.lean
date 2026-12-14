import Mathlib
import R.M00076
import R.M97060
import R.M33473
import R.M00989
import R.M29553
import R.M12810
import R.M89387
import R.M30102
import R.M99152

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

private theorem w315294 {k : Type u} [Field k] {X X' : Scheme.{u}}
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion τ] [AlgebraicGeometry.Smooth (τ ≫ p)] :
    AlgebraicGeometry.Smooth (τ.ker.subschemeι ≫ p) := by
  have key : inv τ.toImage ≫ τ = τ.ker.subschemeι :=
    (IsIso.inv_comp_eq _).mpr τ.toImage_imageι.symm
  have h2 : τ.ker.subschemeι ≫ p = inv τ.toImage ≫ (τ ≫ p) := by
    rw [← Category.assoc, key]
  rw [h2]
  infer_instance

theorem w626933 {X X' : Scheme.{u}} (f : X ⟶ X') (I : X.IdealSheafData) :
    f.ker ≤ I.map f := by
  have h : (⊥ : X.IdealSheafData).map f ≤ I.map f :=
    Scheme.IdealSheafData.map_mono f bot_le
  rwa [Scheme.IdealSheafData.map_bot] at h

theorem w415914 {k : Type u} [Field k] [CharZero k]
    {X X' : Scheme.{u}} (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ]
    [AlgebraicGeometry.Smooth (τ ≫ p)]
    (w441061 : w378854 τ.ker) (I : X.IdealSheafData) (x : ↥X') :
    w900427 (I.map τ) x ≤ 1 := by
  refine le_trans (w599721 (w626933 τ I) x) ?_
  by_cases hx : x ∈ τ.ker.support
  · have : AlgebraicGeometry.Smooth (τ.ker.subschemeι ≫ p) := w315294 p τ
    obtain ⟨U, m, c, S, hxU, hU, hD⟩ :=
      w089691 p τ.ker x hx
    have hD' : τ.ker.comap U.ι = c.w230504 S := hD
    rcases S.eq_empty_or_nonempty with hS | ⟨j, hj⟩
    · subst hS
      exfalso
      have w721131 : c.w230504 (∅ : Finset (Fin m))
          = (⊥ : (w517865 k m).IdealSheafData).comap c.map := by
        rw [w624375.w165618, w864848]
      have w837293 : (U : Set ↥X') ⊆ (τ.ker.support : Set ↥X') := by
        intro y hy
        have hy' : y ∈ Set.range ⇑U.ι.base := by
          rw [Scheme.Opens.range_ι]
          exact hy
        obtain ⟨z, rfl⟩ := hy'
        have h1 : z ∈ ((τ.ker.comap U.ι).support : Set ↥U.toScheme) := by
          rw [hD', w721131, w799235]
          simp [Scheme.IdealSheafData.support_bot]
        rw [w799235] at h1
        exact h1
      have w485066 : irreducibleComponent x ∈ irreducibleComponents ↥X' :=
        irreducibleComponent_mem_irreducibleComponents x
      refine w441061 _ w485066 ?_
      have w005232 := w239424 (isClosed_irreducibleComponent)
        (isIrreducible_irreducibleComponent) U.2 ⟨x, mem_irreducibleComponent, hxU⟩
      rw [← w005232]
      refine closure_minimal ?_ (τ.ker.support).2
      exact fun y hy => w837293 hy.2
    · exact w403455 p hU c S j hj τ.ker hD x hxU
  · have h0 : w900427 τ.ker x = 0 := (w392610 τ.ker x).mpr hx
    rw [h0]
    exact zero_le

theorem w462732 {k : Type u} [Field k]
    {X X' : Scheme.{u}} (p : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ] [Nonempty ↥X]
    (w441061 : w378854 τ.ker) :
    w217395 X < w217395 X' := by
  have hfin : topologicalKrullDim ↥X' < ⊤ :=
    w633283 p ‹AlgebraicGeometry.LocallyOfFiniteType p›
      ‹AlgebraicGeometry.QuasiCompact p›
  have w246726 : Topology.IsClosedEmbedding ⇑τ.base :=
    AlgebraicGeometry.Scheme.Hom.isClosedEmbedding τ
  obtain ⟨z⟩ := ‹Nonempty ↥X›
  refine w953075 X' X (Set.range ⇑τ.base) w246726.isClosed_range
    ⟨τ.base z, z, rfl⟩ ?_ hfin w246726.toIsEmbedding.toHomeomorph
  intro C hC hsub
  exact w441061 C hC (hsub.trans τ.range_subset_ker_support)

end w947660
