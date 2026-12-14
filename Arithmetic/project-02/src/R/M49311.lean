import Mathlib
import R.M25534
import R.M61719
import R.M29553
import R.M18840
import R.M91027
import R.M49707
import R.M05604
import R.M10244
import R.M51575
import R.M76172
import R.M87560
import R.M17238
import R.M28606
import R.M88987
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w332346 {S X : Scheme.{u}} (ι : S ⟶ X) [IsClosedImmersion ι]
    (B : w129261 S) (B' : w129261 X)
    (h : w974216 ι (w389887.w572565 B).v751272 B') : w974216 ι B B' := by
  unfold w974216 at h ⊢
  simp only [w389887.w901122] at h
  exact h

private theorem w912692 (L : w015599.{u}) {A B : w933046.{u}} (h : A = B) :
    HEq ((L A).tow129261) ((L B).tow129261) := by
  subst h
  exact HEq.rfl

theorem w870924 {S X : Scheme.{u}} (ι : S ⟶ X)
    [IsClosedImmersion ι] (w175482 : w129261 S) (B : w129261 X)
    (hBS : w175482.length = 0) (hB : B.length = 0) :
    w974216 ι w175482 B := by
  have key : ∀ i : ℕ, i ≤ w175482.length → i = 0 := by
    intro i hi
    omega
  unfold w974216
  refine ⟨by omega, fun i hi =>
      eqToHom (congrArg w175482.v482225 (key i hi)) ≫ w175482.isoZero.hom ≫ ι ≫ B.isoZero.inv ≫
        eqToHom (congrArg B.v482225 (key i hi)).symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    infer_instance
  · simp
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)

theorem w238765 (T : w933046.{u}) (s : T.v623521)
    {Y : Scheme.{u}} (ι : T.scheme ⟶ Y) [IsClosedImmersion ι] (B : w129261 Y)
    (h : w974216 ι (w519411.w673309 s).tow389887.v751272 B) :
    w974216 ι s.tow129261 B := by
  rw [w519411.w544967] at h
  exact w332346 ι s.tow129261 B h

namespace w027093

theorem w054865 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (w588651 : T.ideal = w896909 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    (w027093.w411859 T).comap (T.boundary.get ⟨j, hj⟩).subschemeι = J := by
  unfold w027093.w411859
  rw [Scheme.IdealSheafData.comap_id, w588651]
  exact w711317 _ J

theorem w643840 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
        (List.take (T.boundary.length - 1) ((w027093.w207566 T).eraseIdx j)) =
      List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) (T.boundary.eraseIdx j) := by
  unfold w027093.w207566
  have h1 : List.map (fun D : T.scheme.IdealSheafData => D.comap (𝟙 T.scheme)) T.boundary
      = T.boundary := by
    simp [Scheme.IdealSheafData.comap_id]
  rw [h1]
  have hlen : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  rw [← hlen, List.take_length]

theorem w829641 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (w588651 : T.ideal = w896909 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    w027093.w838976 T j hj =
      T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j)) := by
  have h1 := w027093.w054865 T j hj J w588651
  have h2 := w027093.w643840 T j hj
  unfold w027093.w838976 w027093.w053637 w933046.subst
  rw [h1, h2]

end w027093

theorem w835190 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (n : ℕ) (L O : w015599.{u})
    (hL : w715467 (fun d => d < n) L O) (j : ℕ)
    (T : w933046.{u}) (hV : T.v225906) (hdim : T.dim ≤ n) (hO : T.w498137)
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.w011900, T.w634298 hft)
    (hj : j < T.boundary.length) (hm : T.mult = 1)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (w295866 : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).v225906)
    (w286097 : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).dim < T.dim)
    (w588651 : T.ideal = w896909 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    w974216 (T.boundary.get ⟨j, hj⟩).subschemeι
      (L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j)))).tow129261
      ((w605563 hres).w645358 L j T).tow129261 := by
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    w027093.w298381 T hV
  by_cases hcs : w185976 T.ideal T.mult = (∅ : Set ↥T.scheme)
  · have hsub : (↑T.ideal.support : Set ↥T.scheme) ⊆ w185976 T.ideal T.mult := by
      intro x hx
      rw [hm]
      exact (w344998 T.ideal x).mpr hx
    rw [hcs] at hsub
    have hsupp : (↑T.ideal.support : Set ↥T.scheme) = ∅ := Set.subset_empty_iff.mp hsub
    have w439702 : T.ideal = ⊤ :=
      (Scheme.IdealSheafData.w241542 T.ideal).mpr hsupp
    have w834774 : J = ⊤ := by
      have h2 : (w896909 (T.boundary.get ⟨j, hj⟩).subschemeι J).comap
          (T.boundary.get ⟨j, hj⟩).subschemeι = J :=
        w711317 (T.boundary.get ⟨j, hj⟩).subschemeι J
      rw [← w588651, w439702] at h2
      rw [← h2]
      simp
    have h0 : w185976 (⊤ : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData) 1
        = (∅ : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := by
      simp [w891125]
    have w806265 : w185976
        (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).ideal
        (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).mult =
        (∅ : Set ↥(T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).scheme) := by
      rw [w933046.w024339, w933046.w767969, w834774, hm]
      exact h0
    refine w870924 _ _ _ ?_ ?_
    · exact hL.w695761 _ w295866 (lt_of_lt_of_le w286097 hdim) w806265
    · exact w527343 hres n L j T hV hdim hO
        (hD hV.w921582) hj hcs
  · have w897953 : w027093.w411115 T j hj = ⊤ :=
      w828552.w625688 T hV j hj J hm w295866 w588651
    rcases w027093.w714426 hres w828552 L j T hV hj hO
        (hD hV.w921582) hcs with
      ⟨-, hpr, w724919, w424931⟩ | ⟨w713276, -⟩
    · have hT : w027093.w838976 T j hj =
          T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)) :=
        w027093.w829641 T j hj J w588651
      have w918774 : HEq ((L (w027093.w838976 T j hj)).tow129261)
          ((L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)))).tow129261) := w912692 L hT
      have hE : (L (w027093.w838976 T j hj)).tow129261 =
          (L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)))).tow129261 := eq_of_heq w918774
      rw [w131387, w424931 w724919, ← hE,
        w389887.w053695]
      have inst : IsClosedImmersion (T.boundary.get ⟨j, hj⟩).subschemeι := inferInstance
      exact @w238765 (w027093.w838976 T j hj)
        (L (w027093.w838976 T j hj)) T.scheme
        (T.boundary.get ⟨j, hj⟩).subschemeι inst _
        (w904547 (T.boundary.get ⟨j, hj⟩).subschemeι
          (w519411.w673309 (L (w027093.w838976 T j hj))).tow389887
          hres w901071 hpr)
    · exact absurd w897953 w713276

end w947660

end
