import Mathlib
import R.M97060
import R.M29553
import R.M53566
import R.M48496
import R.M10244
import R.M76172
import R.M17238
import R.M19847
import R.M99152
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w027093

private theorem w738797 {X : Scheme.{u}} (D : X.IdealSheafData) {W : Scheme.{u}}
    (g : W ⟶ D.subscheme) : D ≤ AlgebraicGeometry.Scheme.Hom.ker (g ≫ D.subschemeι) :=
  (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι D).ge.trans
    (AlgebraicGeometry.Scheme.Hom.le_ker_comp g _)

abbrev w867846 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x | connectedComponent x ⊆
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w947660.w185976 T.ideal T.mult}

abbrev w743576 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen (w867846 T j hj)) :
    (T.boundary.get ⟨j, hj⟩).subscheme.Opens :=
  ⟨w867846 T j hj, h⟩

theorem w435803 (T : w933046.{u}) (hV : T.v225906) : 1 ≤ T.mult :=
  hV.one_le_mult

theorem w937477 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) (s : T.v623521) :
    w208929 (s.w468724 0) ((T.boundary.get ⟨j, hj⟩).comap s.isoZero.hom) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
    simp only [List.get_eq_getElem]
    exact List.getElem_mem hj
  have hD : w208929 T.w011900 (T.boundary.get ⟨j, hj⟩) :=
    ((w992416 T.w011900 T.boundary).1 hV.w240350).1 _ hmem
  rw [w570236.w139657]
  exact w321517.w561387 T.w011900 s.tow129261.isoZero _ hD

theorem w260314 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : IsOpen (w867846 T j hj)) :
    w411115 T j hj =
      AlgebraicGeometry.Scheme.Hom.ker
        ((w743576 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :=
  w584428 T j hj h

theorem w401166 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : ¬ IsOpen (w867846 T j hj)) :
    w411115 T j hj = ⊤ :=
  w515640 T j hj h

theorem w232254 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    ((w411115 T j hj).support : Set ↥T.scheme) ⊆
      ((T.boundary.get ⟨j, hj⟩).support : Set ↥T.scheme) := by
  by_cases h : IsOpen (w867846 T j hj)
  · rw [w260314 T j hj h]
    exact SetLike.coe_subset_coe.mpr
      (AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
        (w738797 (T.boundary.get ⟨j, hj⟩) (w743576 T j hj h).ι))
  · rw [w401166 T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
    exact Set.empty_subset _

def w558238 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) : Prop :=
  ∀ h : IsOpen (w867846 T j hj),
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
        ((AlgebraicGeometry.Scheme.Hom.ker
            ((w743576 T j hj h).ι ≫
              (T.boundary.get ⟨j, hj⟩).subschemeι)).support : Set ↥T.scheme) =
      w867846 T j hj

theorem w205123 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (hc : w558238 T j hj) :
    IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((w411115 T j hj).support : Set ↥T.scheme)) := by
  by_cases h : IsOpen (w867846 T j hj)
  · rw [w260314 T j hj h, hc h]
    exact h
  · rw [w401166 T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot,
      Set.preimage_empty]
    exact isOpen_empty

end w027093

end w947660

end
