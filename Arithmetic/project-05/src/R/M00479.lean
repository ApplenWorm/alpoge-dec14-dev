import Mathlib
import R.M38065
import R.M33221
import R.M97060
import R.M69892
import R.M29553
import R.M95754
import R.M91027
import R.M56247
import R.M00602
import R.M73022
import R.M10244
import R.M33294
import R.M18104
import R.M41129
import R.M01475
import R.M19847
import R.M99152
import R.M45287
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w559205 (T : w933046.{u}) (hV : T.v225906)
    (j : ℕ) (hj : j < T.boundary.length) (z : ↥(T.boundary.get ⟨j, hj⟩).subscheme) :
    IsIrreducible (connectedComponent z) := by
  have : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    w984142 T hV j hj
  have w361782 : w208929 T.w011900 (T.boundary.get ⟨j, hj⟩) :=
    w826036 T hV j hj
  have w387345 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) :=
    ((w887372 T.w011900 (T.boundary.get ⟨j, hj⟩)).mp w361782).2
  have hsep := w594767 T.base (T.boundary.get ⟨j, hj⟩).subscheme
    ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) w387345
  have h1 : connectedComponent z ⊆ irreducibleComponent z :=
    w787834 hsep
      (irreducibleComponent_mem_irreducibleComponents z) mem_irreducibleComponent
  have h2 : irreducibleComponent z ⊆ connectedComponent z :=
    (isIrreducible_irreducibleComponent (x := z)).2.isPreconnected.subset_connectedComponent
      mem_irreducibleComponent
  have he : connectedComponent z = irreducibleComponent z := Set.Subset.antisymm h1 h2
  rw [he]
  exact isIrreducible_irreducibleComponent

theorem w357343 {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (D : X.IdealSheafData) (A : Set X) (hA : IsClosed A)
    (hirr : ∀ w : ↥D.subscheme, IsIrreducible (connectedComponent w))
    (hN : TopologicalSpace.NoetherianSpace ↥D.subscheme)
    (hN' : TopologicalSpace.NoetherianSpace ↥(D.comap g).subscheme)
    (hopen : IsOpen {w : ↥D.subscheme | connectedComponent w ⊆ ⇑D.subschemeι.base ⁻¹' A})
    (w301878 : IsOpen {w : ↥(D.comap g).subscheme |
      connectedComponent w ⊆ ⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)}) :
    w507003 (D.comap g)
        ⟨{w : ↥(D.comap g).subscheme |
            connectedComponent w ⊆ ⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)}, w301878⟩ =
      (w507003 D
        ⟨{w : ↥D.subscheme | connectedComponent w ⊆ ⇑D.subschemeι.base ⁻¹' A}, hopen⟩).comap g := by
  have := hN
  have := hN'
  exact w413110 g D A hA ⟨_, hopen⟩ ⟨_, w301878⟩ rfl rfl
    (TopologicalSpace.NoetherianSpace.w610939 ↥D.subscheme
      (⇑D.subschemeι.base ⁻¹' A))
    (TopologicalSpace.NoetherianSpace.w610939
      ↥(D.comap g).subscheme
      (⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A))) hirr

private theorem w878123 {X Y : Scheme.{u}} (g : Y ⟶ X) (E : List X.IdealSheafData)
    (F : List Y.IdealSheafData) (hF : F = E.map (fun D => D.comap g)) (j : ℕ)
    (hj : j < E.length) (hj' : j < F.length) :
    F.get ⟨j, hj'⟩ = (E.get ⟨j, hj⟩).comap g := by
  subst hF
  simp [List.get_eq_getElem]

private theorem w258733 (T T' : w933046.{u}) (hV : T.v225906)
    (hV' : T'.v225906) (g : T'.scheme ⟶ T.scheme) (w947021 : AlgebraicGeometry.Flat g) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < T'.boundary.length)
    (hD : T'.boundary.get ⟨j, hj'⟩ = (T.boundary.get ⟨j, hj⟩).comap g)
    (hcs : w185976 T'.ideal T'.mult = ⇑g.base ⁻¹' w185976 T.ideal T.mult)
    (w005232 : IsClosed (w185976 T.ideal T.mult)) :
    w027093.w411115 T' j hj' = (w027093.w411115 T j hj).comap g := by
  have := w947021
  have hopen := w359232 T hV j hj
  have w301878 := w359232 T' hV' j hj'
  have hirr : ∀ w : ↥(T.boundary.get ⟨j, hj⟩).subscheme, IsIrreducible (connectedComponent w) :=
    fun w => w559205 T hV j hj w
  have hN : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    w984142 T hV j hj
  have hN' : TopologicalSpace.NoetherianSpace ↥(T'.boundary.get ⟨j, hj'⟩).subscheme :=
    w984142 T' hV' j hj'
  have key : ∀ (D' : T'.scheme.IdealSheafData), D' = (T.boundary.get ⟨j, hj⟩).comap g →
      ∀ (S' : Set ↥D'.subscheme),
        S' = {w : ↥D'.subscheme | connectedComponent w ⊆
            ⇑D'.subschemeι.base ⁻¹' (⇑g.base ⁻¹' w185976 T.ideal T.mult)} →
        ∀ (w704327 : IsOpen S'), TopologicalSpace.NoetherianSpace ↥D'.subscheme →
          w507003 D' ⟨S', w704327⟩ =
            (w507003 (T.boundary.get ⟨j, hj⟩) ⟨w289966 T j hj, hopen⟩).comap g := by
    rintro D' rfl S' rfl w704327 hNN
    exact w357343 g (T.boundary.get ⟨j, hj⟩)
      (w185976 T.ideal T.mult) w005232 hirr hN hNN hopen w704327
  have w181343 : w289966 T' j hj' =
      {w : ↥(T'.boundary.get ⟨j, hj'⟩).subscheme | connectedComponent w ⊆
        ⇑(T'.boundary.get ⟨j, hj'⟩).subschemeι.base ⁻¹'
          (⇑g.base ⁻¹' w185976 T.ideal T.mult)} :=
    congrArg (fun A : Set ↥T'.scheme =>
      {w : ↥(T'.boundary.get ⟨j, hj'⟩).subscheme | connectedComponent w ⊆
        ⇑(T'.boundary.get ⟨j, hj'⟩).subschemeι.base ⁻¹' A}) hcs
  rw [w291922 T j hj hopen, w291922 T' j hj' w301878]
  exact key _ hD _ w181343 w301878 hN'

theorem w000314 (T : w933046.{u}) (hV : T.v225906) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.w011900 = q) (hV' : (T.w140027 Y q h).v225906) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < (T.w140027 Y q h).boundary.length) :
    w027093.w411115 (T.w140027 Y q h) j hj' =
      (w027093.w411115 T j hj).comap h := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.w011900 := hV.smooth
  have hfl : AlgebraicGeometry.Flat h := inferInstance
  have hD : (T.w140027 Y q h).boundary.get ⟨j, hj'⟩ =
      (T.boundary.get ⟨j, hj⟩).comap h :=
    w878123 h T.boundary (T.w140027 Y q h).boundary
      (w933046.w970315 T Y q h) j hj hj'
  have hcs : w185976 (T.w140027 Y q h).ideal (T.w140027 Y q h).mult =
      ⇑h.base ⁻¹' w185976 T.ideal T.mult :=
    w027093.w363812 T hV Y q h hq T.mult
  have w005232 : IsClosed (w185976 T.ideal T.mult) :=
    w016028 T.base T.w011900 T.ideal T.mult
  exact w258733 T (T.w140027 Y q h) hV hV' h hfl j hj hj' hD hcs w005232

theorem w280377 (T : w933046.{u}) (hV : T.v225906) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) (hV' : (T.v288993 L f).v225906) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < (T.v288993 L f).boundary.length) :
    w027093.w411115 (T.v288993 L f) j hj' =
      (w027093.w411115 T j hj).comap
        (pullback.fst T.w011900 (w719513 T.base L f)) := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.w011900 := hV.smooth
  have hfl : AlgebraicGeometry.Flat (pullback.fst T.w011900 (w719513 T.base L f)) :=
    w254129 T L f
  have hD : (T.v288993 L f).boundary.get ⟨j, hj'⟩ =
      (T.boundary.get ⟨j, hj⟩).comap (pullback.fst T.w011900 (w719513 T.base L f)) :=
    w878123 (pullback.fst T.w011900 (w719513 T.base L f)) T.boundary
      (T.v288993 L f).boundary (w933046.w255844 T L f) j hj hj'
  have hcs : w185976 (T.v288993 L f).ideal (T.v288993 L f).mult =
      ⇑(pullback.fst T.w011900 (w719513 T.base L f)).base ⁻¹'
        w185976 T.ideal T.mult :=
    w770519 T.w011900 (CommRingCat.ofHom f) T.ideal T.mult
  have w005232 : IsClosed (w185976 T.ideal T.mult) :=
    w016028 T.base T.w011900 T.ideal T.mult
  exact w258733 T (T.v288993 L f) hV hV'
    (pullback.fst T.w011900 (w719513 T.base L f)) hfl j hj hj' hD hcs w005232

end w947660

end
