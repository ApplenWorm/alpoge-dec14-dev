import Mathlib
import R.M92452
import R.M94334
import R.M91027
import R.M56247
import R.M32825
import R.M50338
import R.M10244
import R.M38837
import R.M99844
import R.M81764
import R.M76036
import R.M85715
import R.M01475
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

namespace w027093

private theorem w134904 {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Smooth g := inferInstance

private theorem w394544 {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Surjective g := inferInstance

private theorem w560455 {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (I : X.IdealSheafData) : I.comap a = I.comap b := by
  rw [h]

private theorem w793510 {X Y W : Scheme.{u}} (a : W ⟶ Y) (b : Y ⟶ X)
    (M : List X.IdealSheafData) :
    List.map (fun D : Y.IdealSheafData => D.comap a)
        (List.map (fun D : X.IdealSheafData => D.comap b) M)
      = List.map (fun D : X.IdealSheafData => D.comap (a ≫ b)) M := by
  induction M with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons]
      rw [← Scheme.IdealSheafData.comap_comp, ih]

private theorem w637778 {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (M : List X.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a) M
      = List.map (fun D : X.IdealSheafData => D.comap b) M := by
  rw [h]

private theorem w137535 {X : Scheme.{u}} {A B B' : List X.IdealSheafData}
    (h : w933046.w189128 A B) (hB : B = B') : w933046.w189128 A B' :=
  hB ▸ h

private theorem w489120 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] (f : T.base →+* K)
    (Z : (T.v288993 K f).scheme.IdealSheafData)
    (w512847 : Z = (T.boundary.get ⟨j, hj⟩).comap (w164210 T K f)) :
    IsPullback (w760063 (w164210 T K f) (T.boundary.get ⟨j, hj⟩) Z w512847)
      (Z.subschemeι ≫ (T.v288993 K f).w011900)
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900)
      (w719513 T.base K f) := by
  have h2 : IsPullback (w164210 T K f) ((T.v288993 K f).w011900) T.w011900
      (w719513 T.base K f) := IsPullback.of_hasPullback _ _
  exact (w863556 _ _ (w164210 T K f)
    (T.boundary.get ⟨j, hj⟩) Z w512847).paste_vert h2

theorem w961940 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.v288993 K f).scheme.IdealSheafData) (w618255 : j < E'.length)
    (w515234 : E'.get ⟨j, w618255⟩ = (T.boundary.get ⟨j, hj⟩).comap (w164210 T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.v288993 K f).scheme.IdealSheafData)
    (w384364 : List (T.v288993 K f).scheme.IdealSheafData)
    (w359123 : I₀' = I₀.comap (w164210 T K f))
    (w081106 : w933046.w189128 (List.take (E'.length - 1) (w384364.eraseIdx j))
      (List.map (fun D => D.comap (w164210 T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))) :
    ∃ (E'' : List ((w053637 T j hj I₀ E₀).v288993 K f).scheme.IdealSheafData)
      (e : (E'.get ⟨j, w618255⟩).subscheme ⟶ ((w053637 T j hj I₀ E₀).v288993 K f).scheme),
      AlgebraicGeometry.Smooth e ∧
      AlgebraicGeometry.Surjective e ∧
      w933046.w189128 E'' ((w053637 T j hj I₀ E₀).v288993 K f).boundary ∧
      e ≫ CategoryTheory.Limits.pullback.fst (w053637 T j hj I₀ E₀).w011900
            (w719513 (w053637 T j hj I₀ E₀).base K f) =
          w042161 T j hj I₀ E₀ (T.v288993 K f).scheme (w164210 T K f)
            (E'.get ⟨j, w618255⟩) w515234 ∧
      e ≫ (((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'').w011900 =
          (E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900 ∧
      w933046.w189128
        (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
          (List.take (E'.length - 1) (w384364.eraseIdx j)))
        (List.map (fun D => D.comap e) E'') ∧
      (((T.v288993 K f).subst (E'.get ⟨j, w618255⟩).subscheme
            ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900)
            (I₀'.comap (E'.get ⟨j, w618255⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
              (List.take (E'.length - 1) (w384364.eraseIdx j)))).v225906 →
          (((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'').v225906) ∧
      (((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'').dim =
        ((T.v288993 K f).subst (E'.get ⟨j, w618255⟩).subscheme
            ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900)
            (I₀'.comap (E'.get ⟨j, w618255⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
              (List.take (E'.length - 1) (w384364.eraseIdx j)))).dim := by
  classical
  subst w359123
  have hsq : IsPullback
      (w760063 (w164210 T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, w618255⟩) w515234)
      ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900)
      (w053637 T j hj I₀ E₀).w011900
      (w719513 (w053637 T j hj I₀ E₀).base K f) :=
    w489120 T j hj K f (E'.get ⟨j, w618255⟩) w515234
  have hQ : IsPullback
      (CategoryTheory.Limits.pullback.fst (w053637 T j hj I₀ E₀).w011900
        (w719513 (w053637 T j hj I₀ E₀).base K f))
      (CategoryTheory.Limits.pullback.snd (w053637 T j hj I₀ E₀).w011900
        (w719513 (w053637 T j hj I₀ E₀).base K f))
      (w053637 T j hj I₀ E₀).w011900
      (w719513 (w053637 T j hj I₀ E₀).base K f) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨w221971, hfst, hsnd, w018517, w575868⟩ :
      ∃ w221971 : _ ≅ _,
        w221971.hom ≫ CategoryTheory.Limits.pullback.fst (w053637 T j hj I₀ E₀).w011900
              (w719513 (w053637 T j hj I₀ E₀).base K f) =
            w760063 (w164210 T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, w618255⟩) w515234 ∧
          w221971.hom ≫ CategoryTheory.Limits.pullback.snd (w053637 T j hj I₀ E₀).w011900
              (w719513 (w053637 T j hj I₀ E₀).base K f) =
            (E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900 ∧
          w221971.inv ≫ w760063 (w164210 T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, w618255⟩) w515234 =
            CategoryTheory.Limits.pullback.fst (w053637 T j hj I₀ E₀).w011900
              (w719513 (w053637 T j hj I₀ E₀).base K f) ∧
          w221971.inv ≫ ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900) =
            CategoryTheory.Limits.pullback.snd (w053637 T j hj I₀ E₀).w011900
              (w719513 (w053637 T j hj I₀ E₀).base K f) :=
    ⟨hsq.isoIsPullback _ _ hQ, hsq.isoIsPullback_hom_fst _ _ hQ,
      hsq.isoIsPullback_hom_snd _ _ hQ, hsq.isoIsPullback_inv_fst _ _ hQ,
      hsq.isoIsPullback_inv_snd _ _ hQ⟩
  have w229689 : w042161 T j hj I₀ E₀ (T.v288993 K f).scheme (w164210 T K f)
        (E'.get ⟨j, w618255⟩) w515234
      = w760063 (w164210 T K f) (T.boundary.get ⟨j, hj⟩)
          (E'.get ⟨j, w618255⟩) w515234 := rfl
  have hbe := w728584 (w164210 T K f) (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, w618255⟩) w515234 (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (w384364.eraseIdx j)) w081106
  refine ⟨List.map (fun D : (E'.get ⟨j, w618255⟩).subscheme.IdealSheafData => D.comap w221971.inv)
      (List.map (fun D : (T.v288993 K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, w618255⟩).subschemeι) (List.take (E'.length - 1) (w384364.eraseIdx j))),
      w221971.hom, ?_, ?_, ?_, hfst.trans w229689.symm, hsnd, ?_, ?_,
      w375303 w221971.symm⟩
  · exact w134904 w221971.hom
  · exact w394544 w221971.hom
  · exact w137535 (w933046.w189128.v663963 w221971.inv hbe)
      (((w793510 w221971.inv (w760063 (w164210 T K f)
            (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, w618255⟩) w515234) _).trans
          (w637778 w018517 _)).trans
        (w933046.w255844 (w053637 T j hj I₀ E₀) K f).symm)
  · exact w137535 (w933046.w189128.v419109 _)
      (((w793510 w221971.hom w221971.inv _).trans
          (w637778 w221971.hom_inv_id _)).trans (w994344 _ _)).symm
  · intro hS
    have w107972 := w769515 w221971.symm
      ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900)
      ((I₀.comap (w164210 T K f)).comap (E'.get ⟨j, w618255⟩).subschemeι) T.mult
      (List.map (fun D : (T.v288993 K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, w618255⟩).subschemeι) (List.take (E'.length - 1) (w384364.eraseIdx j))) hS
    have hp : w221971.symm.hom ≫ ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900)
        = ((w053637 T j hj I₀ E₀).v288993 K f).w011900 := w575868
    have s1 : (I₀.comap (w164210 T K f)).comap (E'.get ⟨j, w618255⟩).subschemeι
        = (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap
            (w760063 (w164210 T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, w618255⟩) w515234) :=
      (w735625 (w164210 T K f) (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, w618255⟩) w515234 I₀).symm
    have hI : ((I₀.comap (w164210 T K f)).comap
          (E'.get ⟨j, w618255⟩).subschemeι).comap w221971.symm.hom
        = ((w053637 T j hj I₀ E₀).v288993 K f).ideal :=
      (congrArg (fun J : (E'.get ⟨j, w618255⟩).subscheme.IdealSheafData => J.comap w221971.symm.hom)
          s1).trans
        (((Scheme.IdealSheafData.comap_comp _ w221971.symm.hom _).symm.trans
            (w560455 w018517 _)).trans
          (w933046.w013492 (w053637 T j hj I₀ E₀) K f).symm)
    exact w829623 hp hI rfl rfl w107972

end w027093

end w947660
