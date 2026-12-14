import Mathlib
import R.M28711
import R.M86160
import R.M66343
import R.M97060
import R.M33473
import R.M69892
import R.M17658
import R.M99909
import R.M80962
import R.M88869
import R.M91027
import R.M81686
import R.M85715
import R.M30253
import R.M01475
import R.M47355
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w076277 {k K : Type u} [Field k] [Field K]
    [CharZero k] [CharZero K] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (Spec.map φ))]
    (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData)
    (h : w636910 k p A m H) :
    w636910 K (pullback.snd p (Spec.map φ))
      (A.comap (pullback.fst p (Spec.map φ))) m
      (H.comap (pullback.fst p (Spec.map φ))) := by
  intro y
  obtain ⟨U, hU, hxU, w869464⟩ := h ((pullback.fst p (Spec.map φ)).base y)
  have w440107 : IsAffineOpen (pullback.fst p (Spec.map φ) ⁻¹ᵁ U) :=
    hU.preimage (pullback.fst p (Spec.map φ))
  refine ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, w440107, hxU, ?_⟩
  rcases w869464 with ⟨hdisj, w876690⟩ | ⟨n, c, j, hH, w171211⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [w770519 p φ A m, Set.disjoint_left]
      intro a ha ha'
      exact Set.disjoint_left.mp hdisj ha ha'
    · have h1 := w581809 (pullback.fst p (Spec.map φ)) H U
      rw [w876690, Scheme.IdealSheafData.comap_top] at h1
      exact h1
  · right
    refine ⟨n, c.w663095 (w504609 p φ), j, ?_, ?_⟩
    · refine w171447 w440107
        (c.w663095 (w504609 p φ))
        (H.comap (pullback.fst p (Spec.map φ))) {j} ?_
      rw [Scheme.IdealSheafData.w513275 H (pullback.fst p (Spec.map φ))
          ⟨U, hU⟩ ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, w440107⟩ le_rfl,
        c.w301477 hU H {j} hH, Ideal.map_span]
      simp only [Finset.coe_singleton, Set.image_singleton]
      rw [w624375.w829012]
    · refine (w945913 K (pullback.snd p (Spec.map φ))
        (A.comap (pullback.fst p (Spec.map φ))) m w440107
        (c.w663095 (w504609 p φ)) j).mpr ?_
      rw [w994226 p φ m A,
        Scheme.IdealSheafData.w513275 (w054139 k p A m)
          (pullback.fst p (Spec.map φ)) ⟨U, hU⟩
          ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, w440107⟩ le_rfl,
        w624375.w829012]
      exact Ideal.mem_map_of_mem _ ((w945913 k p A m hU c j).mp w171211)

namespace w894219

private theorem w489126 (k L : Type u) [Field k] [Field L]
    [CharZero k] [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p] (f : k →+* L)
    [hft : AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (w719513 k L f))]
    (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData)
    (h : w636910 k p A m H) :
    w636910 L (pullback.snd p (w719513 k L f))
      (A.comap (pullback.fst p (w719513 k L f))) m
      (H.comap (pullback.fst p (w719513 k L f))) := by
  revert hft
  rw [w754407 k L f]
  intro hft
  exact @w076277 k L _ _ _ _ X p _ _
    (CommRingCat.ofHom f) hft A m H h

private theorem w539495 (k L : Type u) [Field k] [Field L]
    {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (f : k →+* L)
    (H : X.IdealSheafData) (w937731 : w059955 p [H]) :
    w059955 (pullback.snd p (w719513 k L f))
      [H.comap (pullback.fst p (w719513 k L f))] := by
  rw [w754407 k L f]
  exact w304152 p (CommRingCat.ofHom f) [H] w937731

theorem w942129 : w751240.{u} := by
  intro S L instL w604230 f hV hV' H hadm w937731
  refine ⟨?_, ?_⟩
  · rw [S.w697028 L f, S.w013492 L f, S.w445371 L f]
    intro w974165
    exact @w489126 S.base L S.instField instL hV.charZero
      w604230 S.scheme S.w011900 hV.smooth hV.w921582 f w974165 S.ideal S.mult H
      (@hadm hV.w921582)
  · rw [S.w697028 L f]
    exact @w539495 S.base L S.instField instL S.scheme S.w011900
      hV.smooth f H w937731

end w894219

end w947660

end
