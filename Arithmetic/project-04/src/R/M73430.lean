import Mathlib
import R.M49179
import R.M04974

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace w947660

private theorem w482999 {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ Y) :
    I.map f = (I.subschemeι ≫ f).ker := rfl

private theorem w893007 {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) :
    I.comap f = (pullback.fst f I.subschemeι).ker := rfl

theorem w917291 {W X X' W' : Scheme.{u}} {f : W ⟶ X} {g : X' ⟶ X}
    {g' : W' ⟶ W} {f' : W' ⟶ X'} (H : IsPullback g' f' f g)
    [QuasiCompact f] [AlgebraicGeometry.Flat g] (I : W.IdealSheafData) :
    (I.map f).comap g = (I.comap g').map f' := by
  have hqc : QuasiCompact (I.subschemeι ≫ f) := inferInstance
  have S : IsPullback (pullback.snd g' I.subschemeι) (pullback.fst g' I.subschemeι ≫ f')
      (I.subschemeι ≫ f) g := (IsPullback.of_hasPullback g' I.subschemeι).flip.paste_vert H
  have w303694 : QuasiCompact (pullback.fst g' I.subschemeι ≫ f') := w836150 S
  have h1 := w900051 S
  rw [w482999, ← h1, Scheme.Hom.ker_comp, w893007]

theorem w750743 {W X X' W' : Scheme.{u}} {f : W ⟶ X} {g : X' ⟶ X}
    {g' : W' ⟶ W} {f' : W' ⟶ X'} (H : IsPullback f' g' g f)
    [QuasiCompact f] [AlgebraicGeometry.Flat g] (I : W.IdealSheafData) :
    (I.map f).comap g = (I.comap g').map f' :=
  w917291 H.flip I

theorem w288918 {W X X' : Scheme.{u}} (f : W ⟶ X) (g : X' ⟶ X)
    [QuasiCompact f] [AlgebraicGeometry.Flat g] (I : W.IdealSheafData) :
    (I.map f).comap g = (I.comap (pullback.fst f g)).map (pullback.snd f g) :=
  w917291 (IsPullback.of_hasPullback f g) I

theorem w828643 {W X Q : Scheme.{u}} (γ : W ⟶ X)
    [QuasiCompact γ] [AlgebraicGeometry.Flat γ] {p q : Q ⟶ W} (H : IsPullback p q γ γ)
    (I : W.IdealSheafData) (hI : I.comap p = I.comap q) :
    (I.map γ).comap γ = I := by
  have key := w917291 H I
  rw [hI] at key
  rw [key]
  obtain ⟨s, hsq⟩ : ∃ s : W ⟶ Q, s ≫ q = 𝟙 W :=
    ⟨H.lift (𝟙 W) (𝟙 W) rfl, H.lift_snd _ _ _⟩
  refine le_antisymm ?_ (Scheme.IdealSheafData.le_map_comap I q)
  have h1 := Scheme.IdealSheafData.comap_map_le (I.comap q) q
  have h2 : (((I.comap q).map q).comap q).comap s ≤ ((I.comap q).comap s) :=
    Scheme.IdealSheafData.comap_mono s h1
  rwa [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hsq,
    Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id] at h2

theorem w244902 {W X : Scheme.{u}} (γ : W ⟶ X)
    [QuasiCompact γ] [AlgebraicGeometry.Flat γ] (I : W.IdealSheafData)
    (hI : I.comap (pullback.fst γ γ) = I.comap (pullback.snd γ γ)) :
    (I.map γ).comap γ = I :=
  w828643 γ (IsPullback.of_hasPullback γ γ) I hI

theorem w161359 {W X : Scheme.{u}} (γ : W ⟶ X)
    [QuasiCompact γ] [AlgebraicGeometry.Flat γ] [AlgebraicGeometry.Surjective γ]
    (Z : X.IdealSheafData) (I : W.IdealSheafData) (hI : Z.comap γ = I) :
    Z = I.map γ := by
  subst hI
  refine v311259.w178818 γ _ _ ?_
  refine (w244902 γ (Z.comap γ) ?_).symm
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, pullback.condition]

end w947660
