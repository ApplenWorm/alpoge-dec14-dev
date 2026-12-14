import Mathlib
import R.M61719
import R.M38065
import R.M97060
import R.M29553
import R.M55916
import R.M18840
import R.M91027
import R.M00602
import R.M10244
import R.M18104
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w027093

theorem w625688
    (T : w933046.{u}) (hV : T.v225906) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (hm : T.mult = 1)
    (w800715 : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).v225906)
    (w489992 : T.ideal = w896909 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    w027093.w411115 T j hj = ⊤ := by
  by_cases h : IsOpen (w289966 T j hj)
  · have hnz : w378854 J := w800715.w388907
    have hcomap : T.ideal.comap (T.boundary.get ⟨j, hj⟩).subschemeι = J := by
      rw [w489992]
      exact w711317 _ J
    have hsub : ∀ y : ↥(T.boundary.get ⟨j, hj⟩).subscheme,
        (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ (T.ideal.support : Set ↥T.scheme) →
        y ∈ (J.support : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := by
      intro y hy
      have h1 := (w723165 T.ideal
        ((T.boundary.get ⟨j, hj⟩).subschemeι y)).mpr hy
      have h2 := w924105 (T.boundary.get ⟨j, hj⟩).subschemeι T.ideal y
      rw [hcomap] at h2
      exact (w723165 J y).mp (le_trans h1 h2)
    have hempty : w289966 T j hj = ∅ := by
      ext x
      refine ⟨fun hx => ?_, fun hx => ((Set.mem_empty_iff_false x).mp hx).elim⟩
      exfalso
      obtain ⟨C, w160636, hxC, w357194⟩ :=
        exists_preirreducible ({x} : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme)
          isIrreducible_singleton.2
      have w298559 : x ∈ C := hxC rfl
      have hC : C ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
        ⟨⟨⟨x, w298559⟩, w160636⟩, fun u hu w792005 => le_of_eq (w357194 u hu.2 w792005)⟩
      refine hnz C hC ?_
      intro y w567796
      have hyc : y ∈ connectedComponent x :=
        w160636.isPreconnected.subset_connectedComponent w298559 w567796
      have h1 := hx hyc
      rw [hm] at h1
      have w860464 : (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ w185976 T.ideal 1 := h1
      exact hsub y ((w344998 T.ideal _).mp w860464)
    rw [w291922 T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.w241542,
      w999010 (T.boundary.get ⟨j, hj⟩) ⟨w289966 T j hj, h⟩
        (w468945 T hV j hj), Set.image_eq_empty]
    exact hempty
  · exact w668268 T j hj h

end w027093

end w947660

end
