import Mathlib
import R.M97060
import R.M13793
import R.M29553
import R.M55916
import R.M17658
import R.M27196

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660.w315883

noncomputable def w889010 : w432399.{u} :=
  fun _ T => Scheme.IdealSheafData.vanishingIdeal T

theorem w198017 (X : Scheme.{u}) (T : Closeds ↥X) :
    w889010 X T = Scheme.IdealSheafData.vanishingIdeal T := rfl

def w861905 : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (U : W.Opens) (D : (U.toScheme).IdealSheafData),
    w208929 (U.ι ≫ p) D →
    ∀ (T : Closeds ↥(D.subscheme)) (y : ↥(D.subscheme)),
      IsGenericPoint y (T : Set ↥(D.subscheme)) →
      (T : Set ↥(D.subscheme)) ∉ irreducibleComponents ↥(D.subscheme) →
      w900427 (w889010 D.subscheme T) y = 1

def w906792 : Prop :=
  ∀ (W : Scheme.{u}) (N : W.IdealSheafData) (U : W.Opens)
    (H : (U.toScheme).IdealSheafData) (T : Closeds ↥W) (S : Closeds ↥(H.subscheme))
    (x : ↥(H.subscheme)),
    (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
    (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
    w529250 N (w889010 W T) ((H.subschemeι ≫ U.ι).base x) →
    w529250 ((N.comap U.ι).comap H.subschemeι) (w889010 H.subscheme S) x

def w187587 : Prop :=
  ∀ (W : Scheme.{u}) (T : Closeds ↥W) (V : W.Opens) (S : Closeds ↥(V.toScheme)),
    (S : Set ↥(V.toScheme)) = V.ι.base ⁻¹' (T : Set ↥W) →
    (w889010 W T).comap V.ι = w889010 V.toScheme S

def w295576 : Prop :=
  ∀ (W : Scheme.{u}) (I J : W.IdealSheafData) (x : ↥W),
    w529250 I J x → w900427 I x = w900427 J x

private theorem w164278 {W : Scheme.{u}} {I J : W.IdealSheafData} {U U' : W.Opens}
    (h : U' ≤ U) (w214820 : I.comap U.ι = J.comap U.ι) :
    I.comap U'.ι = J.comap U'.ι := by
  have hι : W.homOfLE h ≫ U.ι = U'.ι := by simp
  rw [← hι, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, w214820]

theorem w151243 (W : Scheme.{u}) (V : W.Opens) (I J : W.IdealSheafData)
    (y : ↥(V.toScheme)) (h : w529250 I J (V.ι.base y)) :
    w529250 (I.comap V.ι) (J.comap V.ι) y := by
  obtain ⟨U, hU, w214820⟩ := (w783211 I J (V.ι.base y)).mp h
  refine (w783211 _ _ _).mpr ⟨V.ι ⁻¹ᵁ U, hU, ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι V.ι U, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_comp, w214820]

theorem w666715 (W : Scheme.{u}) (V : W.Opens) (I : W.IdealSheafData)
    (y : ↥(V.toScheme)) :
    w900427 (I.comap V.ι) y = w900427 I (V.ι.base y) :=
  w947660.w602465 V.ι I y

theorem w653032 : w295576.{u} := by
  intro W I J x h
  obtain ⟨U, hxU, w214820⟩ := (w783211 I J x).mp h
  obtain ⟨y, hy⟩ : ∃ y : ↥(U.toScheme), U.ι.base y = x := by
    have hx : x ∈ Set.range ⇑U.ι.base := by simpa using hxU
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy⟩
  rw [← hy, ← w666715 W U I y, ← w666715 W U J y, w214820]

theorem w503885
    (h1 : w861905.{u}) (h2 : w906792.{u})
    (h3 : w187587.{u}) (h4 : w295576.{u}) :
    w391966 w889010.{u} :=
  { w646332 := w151243
    w578147 := by
      intro W I J K x hIJ hJK
      obtain ⟨w383021, hx1, e1⟩ := (w783211 I J x).mp hIJ
      obtain ⟨w851666, hx2, e2⟩ := (w783211 J K x).mp hJK
      exact (w783211 I K x).mpr
        ⟨w383021 ⊓ w851666, ⟨hx1, hx2⟩,
          (w164278 inf_le_left e1).trans (w164278 inf_le_right e2)⟩
    w918994 := fun W X f I J => Scheme.IdealSheafData.w918994 I J f
    base_comp := fun X Y Z f g x => by simp
    isClosed_support := fun W I => I.support.isClosed
    w101563 := fun W I =>
      IsClosedImmersion.isClosedEmbedding (f := I.subschemeι)
    w789881 := fun W U => U.ι.isOpenEmbedding.toIsEmbedding
    w340944 := fun W U => U.2
    w682443 := w666715
    w563547 := h4
    w536769 := h1
    range_ι := fun W U => by simp
    range_subschemeι := fun W I => by simp
    support_mul := fun W I J => by
      rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
    w148031 := fun W I h => (w027300 I).mp h
    w898731 := fun W T => by simp [w889010]
    top_mul := fun W I => by simp
    w288071 := h2
    w829596 := h3 }

theorem w963316
    (h1 : w861905.{u}) (h2 : w906792.{u})
    (h3 : w187587.{u}) :
    w391966 w889010.{u} :=
  w503885 h1 h2 h3 w653032

end w947660.w315883
