import Mathlib
import R.M25534
import R.M66304
import R.M40120
import R.M82921
import R.M97060
import R.M26590
import R.M74765
import R.M18840
import R.M80962
import R.M91027
import R.M93728
import R.M40691
import R.M10244
import R.M51575
import R.M14553
import R.M27474
import R.M68970
import R.M28606
import R.M88987
import R.M07460
import R.M49967
import R.M19847
import R.M45126
import R.M99152
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w027093

theorem w110418 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (t : ℕ) :
    w186301 hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (w663906 hres hno T j hj I₀ E₀ s hpr).map t ≫
        w186301 hres hno T j hj I₀ E₀ s hpr t := by
  show (w663906 hres hno T j hj I₀ E₀ s hpr).proj (t + 1) ≫ T.w011900 =
      (w663906 hres hno T j hj I₀ E₀ s hpr).map t ≫
        ((w663906 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.w011900)
  rw [w389887.w375097, Category.assoc]

theorem w752634 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (t : ℕ) (ht : t < s.length) :
    Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr t)) :=
  w149782 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr t ht

namespace w054639

private theorem w156487.{v, w} {α : Type v} {β : Type w} (f : α → β)
    (M : List β) (L : List α) (i : ℕ) (hi : i < L.length)
    (h : i < (L.map f ++ M).length) :
    (L.map f ++ M)[i]'h = f (L[i]'hi) := by
  rw [List.getElem_append_left (by simpa using hi), List.getElem_map]

theorem v639272 {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916} {t : ℕ}
    (w189019 : w054639 hres hno T j hj I₀ E₀ s hpr t)
    (w766263 : w308203 T.base T.w011900 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (w053637 T j hj I₀ E₀).v225906) (hlift : w374531.{u})
    (ht : t < s.length) :
    w054639 hres hno T j hj I₀ E₀ s hpr (t + 1) := by
  have hlen : (w663906 hres hno T j hj I₀ E₀ s hpr).length = s.length :=
    w380489 hres hno T j hj I₀ E₀ s hpr
  have w289653 : w718279 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).center t) :=
    (w663906 hres hno T j hj I₀ E₀ s hpr).w422292 t (by rw [hlen]; exact ht)
  have w744342 : AlgebraicGeometry.IsNoetherian
      ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    w174852 hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
  have w230631 : TopologicalSpace.NoetherianSpace
      ↥((w663906 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have w183878 : AlgebraicGeometry.IsLocallyNoetherian
      ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have w997528 : AlgebraicGeometry.IsNoetherian
      ((w519411.w673309 s).tow389887.obj (t + 1)) :=
    w570236.w052950 w653086 hV s (t + 1) (by omega)
  have w164869 : AlgebraicGeometry.IsLocallyNoetherian
      ((w519411.w673309 s).tow389887.obj (t + 1)) := inferInstance
  have w387345 : AlgebraicGeometry.Smooth (w186301 hres hno T j hj I₀ E₀ s hpr t) :=
    w189019.w324902
  have w752585 : w537593 (w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t) :=
    w189019.w288112 hlift ht
  have w360591 : w537593 (w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr t) ::
        ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j) :=
    w189019.w493754 hlift ht
  have w373900 : Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr t) ≤
      (w663906 hres hno T j hj I₀ E₀ s hpr).center t :=
    w147196 hres hno T j hj I₀ E₀ s hpr t
  have w640344 : Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr t)) :=
    w752634 hres hno T j hj I₀ E₀ s hpr t ht
  have hps : w186301 hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (w663906 hres hno T j hj I₀ E₀ s hpr).map t ≫
        w186301 hres hno T j hj I₀ E₀ s hpr t :=
    w110418 hres hno T j hj I₀ E₀ s hpr t
  have w595798 : AlgebraicGeometry.Smooth
      ((w663906 hres hno T j hj I₀ E₀ s hpr).map t ≫
        w186301 hres hno T j hj I₀ E₀ s hpr t) :=
    w335140 w752585 w289653
  have w396954 : AlgebraicGeometry.Smooth
      (w186301 hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [hps]; exact w595798
  have w631949 : w059955 (w186301 hres hno T j hj I₀ E₀ s hpr (t + 1))
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ (t + 1)) := by
    rw [hps, w389887.w107889]
    exact w183168
      (w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t) w289653 w189019.w414394 w752585
  have w472175 : j < ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).length := w189019.w385908
  have hidx : j < ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ (t + 1)).length := by
    have h1 : ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).length = E₀.length + t :=
      w389887.w190400 _ _ _
    have h2 : ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ (t + 1)).length
        = E₀.length + (t + 1) := w389887.w190400 _ _ _
    omega
  have w611033 : j < (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).map
      (w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).center t))).length := by
    rw [List.length_map]; exact w472175
  have hj2 : j < ((((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).map
        (w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
          ((w663906 hres hno T j hj I₀ E₀ s hpr).center t))) ++
      [w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)]).length := by
    rw [List.length_append]
    omega
  have w515234 : ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ (t + 1))[j]'hidx =
      Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [w640344, ← w189019.w987021]
    refine (List.getElem_of_eq
      (w389887.w107889 (w663906 hres hno T j hj I₀ E₀ s hpr) E₀ t) hidx).trans ?_
    exact w156487
      (w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).center t))
      [w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)]
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t) j w472175 hj2
  have w362383 : ((w663906 hres hno T j hj I₀ E₀ s hpr).center t).comap
      (w217601 hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
    rw [w800443 hres hno T j hj I₀ E₀ s hpr t]
    exact w711317
      (w217601 hres hno T j hj I₀ E₀ s hpr t) (s.center t)
  have hA : ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ (t + 1)).eraseIdx j =
      List.map (w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
          ((w663906 hres hno T j hj I₀ E₀ s hpr).center t))
        (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j) ++
        [w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
          ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)] := by
    rw [w389887.w107889, List.eraseIdx_append_of_lt_length w611033, List.eraseIdx_map]
  have hB := w340046
    (w186301 hres hno T j hj I₀ E₀ s hpr t)
    ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
    ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
    (w217601 hres hno T j hj I₀ E₀ s hpr t)
    (w217601 hres hno T j hj I₀ E₀ s hpr (t + 1))
    (s.w058096 t)
    (w169098 hres hno T j hj I₀ E₀ s hpr t) w640344
    (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j) w360591 w373900 w289653
  have w535910 : List.map
      (fun D => D.comap (w217601 hres hno T j hj I₀ E₀ s hpr (t + 1)))
      (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ (t + 1)).eraseIdx j) =
      s.boundary (t + 1) := by
    rw [hA, hB, w189019.w468255, w362383]
    exact (s.w014886 t ht).symm
  have w182131 : ∀ l, l ≤ T.mult →
      w972738 hres hno T j hj I₀ E₀ s hpr l t ≤
        (w663906 hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) :=
    fun l hl => w189019.w953689 w766263 hm hV hlift ht l hl
  have hK' : ∀ l, l ≤ T.mult →
      w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
          ((w663906 hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) *
          w972738 hres hno T j hj I₀ E₀ s hpr l (t + 1) =
        (w972738 hres hno T j hj I₀ E₀ s hpr l t).comap
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map t) := fun l hl =>
    w389887.w212573 (w663906 hres hno T j hj I₀ E₀ s hpr)
      (w636749 T.base T.w011900 l I₀) (T.mult - l) t
      (w189019.w295958 w766263 hm hV hlift ht l hl)
  refine ⟨?_, hidx, ?_, w535910, w631949, w515234, w396954⟩
  · intro l hl i hi
    by_cases w571671 : i < t
    · exact w189019.w297371 l hl i w571671
    · have w278394 : i = t := by omega
      rw [w278394]
      exact w189019.w295958       w766263 hm hV hlift ht l hl
  · intro w378534 w520583 n hn
    have w026332 : AlgebraicGeometry.Smooth
        (w186301 hres hno T j hj I₀ E₀ s hpr (t + 1)) := w378534
    have w657588 : AlgebraicGeometry.LocallyOfFiniteType
        (w186301 hres hno T j hj I₀ E₀ s hpr (t + 1)) := w520583
    have hest : ∀ m, m < T.mult →
        w636749 T.base (w186301 hres hno T j hj I₀ E₀ s hpr t) m
            (w972738 hres hno T j hj I₀ E₀ s hpr 0 t) ≤
          ⨆ l ≤ m, w376506 T.base
            (w186301 hres hno T j hj I₀ E₀ s hpr t)
            (Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr t)) (m - l)
            (w972738 hres hno T j hj I₀ E₀ s hpr l t) := by
      intro m hm'
      rw [w746179]
      exact w189019.w315986 m hm'
    have key := w642956
      T.base (w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr t))
      (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j)
      w360591 w373900 w289653 T.mult
      (fun l => w972738 hres hno T j hj I₀ E₀ s hpr l t) w182131 hest
      (fun l => w972738 hres hno T j hj I₀ E₀ s hpr l (t + 1)) hK' n hn
    have h0 : w636749 T.base
          (w186301 hres hno T j hj I₀ E₀ s hpr (t + 1)) n
          ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult (t + 1)) =
        w636749 T.base
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map t ≫
            w186301 hres hno T j hj I₀ E₀ s hpr t) n
          (w972738 hres hno T j hj I₀ E₀ s hpr 0 (t + 1)) := by
      rw [w746179]
      exact w955238
        (w186301 hres hno T j hj I₀ E₀ s hpr (t + 1))
        ((w663906 hres hno T j hj I₀ E₀ s hpr).map t ≫
          w186301 hres hno T j hj I₀ E₀ s hpr t) hps n _
    have h1 : (⨆ l ≤ n, w376506 T.base
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map t ≫
            w186301 hres hno T j hj I₀ E₀ s hpr t)
          (w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
            ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
            (Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr t))) (n - l)
          (w972738 hres hno T j hj I₀ E₀ s hpr l (t + 1))) =
        ⨆ l ≤ n, w376506 T.base
          (w186301 hres hno T j hj I₀ E₀ s hpr (t + 1))
          (Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr (t + 1))) (n - l)
          (w972738 hres hno T j hj I₀ E₀ s hpr l (t + 1)) := by
      rw [w640344]
      exact iSup_congr fun l => iSup_congr fun _ =>
        w439585
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map t ≫
            w186301 hres hno T j hj I₀ E₀ s hpr t)
          (w186301 hres hno T j hj I₀ E₀ s hpr (t + 1)) hps.symm _ _ _
    exact le_trans (le_of_eq h0) (le_trans key (le_of_eq h1))

end w054639

end w027093

end w947660

end
