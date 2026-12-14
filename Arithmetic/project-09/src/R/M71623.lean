import Mathlib
import R.M25534
import R.M47406
import R.M43716
import R.M66304
import R.M40120
import R.M82921
import R.M26590
import R.M74765
import R.M18840
import R.M80962
import R.M91027
import R.M93728
import R.M10244
import R.M51575
import R.M14553
import R.M19742
import R.M27474
import R.M68970
import R.M77064
import R.M53264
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

namespace w745360

private theorem w188475 {α β : Type*} (f : α → β) (L : List α) (w164232 : List β)
    (L' : List β) (hL : L' = L.map f ++ w164232) (i : ℕ) (hi : i < L.length) (hi' : i < L'.length) :
    L'[i]'hi' = f (L[i]'hi) := by
  subst hL
  have h1 : i < (L.map f).length := by simpa using hi
  rw [List.getElem_append_left h1, List.getElem_map]

theorem v639272 {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916}
    {U₀ : (s.tow129261.v482225 0).Opens} {t : ℕ}
    (hinv : w745360 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (w766263 : w308203 T.base T.w011900 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (w053637 T j hj I₀ E₀).v225906) (hlift : w374531.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.tow129261.v482225 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.tow129261.v482225 0))) ⊆
      (U₀ : Set ↥(s.tow129261.v482225 0)))
    (ht : t < s.length) :
    w745360 hres hno T j hj I₀ E₀ s hpr U₀ (t + 1) := by
  have w805141 : AlgebraicGeometry.Smooth (w186301 hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.w324902
  have w744165 : AlgebraicGeometry.IsNoetherian ((w663906 hres hno T j hj I₀ E₀ s hpr).obj t) :=
    w174852 hres hno T j hj I₀ E₀ s hpr t (by omega)
  have w744342 : AlgebraicGeometry.IsNoetherian ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    w174852 hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
  have w997528 : AlgebraicGeometry.IsNoetherian (s.tow129261.v482225 (t + 1)) :=
    w570236.w052950 w653086 hV s (t + 1) (by omega)
  have w679712 : AlgebraicGeometry.IsNoetherian (s.tow129261.v482225 t) :=
    w570236.w052950 w653086 hV s t (by omega)
  have hci : AlgebraicGeometry.IsClosedImmersion
      (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    w781446 T j hj I₀ E₀ s hres hno hpr U₀ hU t
  have w920921 : AlgebraicGeometry.IsClosedImmersion
      (w478324 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) :=
    w781446 T j hj I₀ E₀ s hres hno hpr U₀ hU (t + 1)
  have htd : t < (w663906 hres hno T j hj I₀ E₀ s hpr).length := by
    rw [w380489]; exact ht
  have hπ := (w663906 hres hno T j hj I₀ E₀ s hpr).w422292 t htd
  have w523757 := w628403 hres hno T j hj I₀ E₀ s hpr U₀ hU hm hsupp t ht
  have w088218 := hinv.w493754 hlift hm hV hU hsupp ht
  have w752585 := hinv.w288112 hlift hm hV hU hsupp ht
  have w760387 : AlgebraicGeometry.Smooth
      ((w663906 hres hno T j hj I₀ E₀ s hpr).map t ≫
        w186301 hres hno T j hj I₀ E₀ s hpr t) :=
    w335140 w088218 hπ
  have hps : w186301 hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (w663906 hres hno T j hj I₀ E₀ s hpr).map t ≫
        w186301 hres hno T j hj I₀ E₀ s hpr t :=
    w110418 hres hno T j hj I₀ E₀ s hpr t
  have w174800 : Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) =
      w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)) :=
    w611233 T j hj I₀ E₀ s hres hno hpr U₀ hU t ht
  have hidx : j < ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ (t + 1)).length := by
    have h := hinv.w385908
    rw [w389887.w190400] at h ⊢
    omega
  refine ⟨?_, hidx, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
    · exact hinv.w297371 l hl i h
    · subst h
      exact hinv.w295958 w766263 hm hV hlift hU hsupp ht l hl
  · intro w520583 n hn
    have hest : ∀ m, m < T.mult →
        w636749 T.base (w186301 hres hno T j hj I₀ E₀ s hpr t) m
            (w972738 hres hno T j hj I₀ E₀ s hpr 0 t) ≤
          ⨆ l, ⨆ _ : l ≤ m, w376506 T.base
            (w186301 hres hno T j hj I₀ E₀ s hpr t)
            (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)) (m - l)
            (w972738 hres hno T j hj I₀ E₀ s hpr l t) := by
      intro m w930122
      rw [w746179]
      exact hinv.w315986 m w930122
    have hK : ∀ l, l ≤ T.mult →
        w972738 hres hno T j hj I₀ E₀ s hpr l t ≤
          (w663906 hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := fun l hl =>
      hinv.w953689 w766263 hm hV hlift hU hsupp ht l hl
    have hK' : ∀ l, l ≤ T.mult →
        w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
              ((w663906 hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) *
            w972738 hres hno T j hj I₀ E₀ s hpr l (t + 1) =
          (w972738 hres hno T j hj I₀ E₀ s hpr l t).comap
            ((w663906 hres hno T j hj I₀ E₀ s hpr).map t) := by
      intro l hl
      exact w389887.w212573 _ _ _ _
        (hinv.w295958 w766263 hm hV hlift hU hsupp ht l hl)
    have hqc : AlgebraicGeometry.QuasiCompact
        (w547425 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
          ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
          (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t))) :=
      w947660.w440212 _ _ _
    have key := w642956
      T.base (w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t))
      (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j) w088218 w523757 hπ T.mult
      (fun l => w972738 hres hno T j hj I₀ E₀ s hpr l t) hK hest
      (fun l => w972738 hres hno T j hj I₀ E₀ s hpr l (t + 1)) hK' n hn
    have e1 : w636749 T.base (w186301 hres hno T j hj I₀ E₀ s hpr (t + 1)) n
          ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult (t + 1)) =
        w636749 T.base
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map t ≫
            w186301 hres hno T j hj I₀ E₀ s hpr t) n
          ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult (t + 1)) :=
      w955238 _ _ hps _ _
    have e2 : ∀ l : ℕ,
        w376506 T.base (w186301 hres hno T j hj I₀ E₀ s hpr (t + 1))
            (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1))) (n - l)
            (w972738 hres hno T j hj I₀ E₀ s hpr l (t + 1)) =
          w376506 T.base
            ((w663906 hres hno T j hj I₀ E₀ s hpr).map t ≫
              w186301 hres hno T j hj I₀ E₀ s hpr t)
            (w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
              ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
              (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t))) (n - l)
            (w972738 hres hno T j hj I₀ E₀ s hpr l (t + 1)) := by
      intro l
      rw [w174800]
      exact w439585 _ _ hps _ _ _
    rw [e1]
    simp only [e2]
    have h0 : (w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult (t + 1) =
        w972738 hres hno T j hj I₀ E₀ s hpr 0 (t + 1) :=
      (w746179 hres hno T j hj I₀ E₀ s hpr (t + 1)).symm
    rw [h0]
    exact key
  · have hbs := w389887.w107889 (w663906 hres hno T j hj I₀ E₀ s hpr) E₀ t
    have hlen : j < (List.map (w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).center t))
        ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t)).length := by
      simpa using hinv.w385908
    have w833602 : ((w663906 hres hno T j hj I₀ E₀ s hpr).center t).comap
        (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t) =
        (s.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι := by
      rw [w682433 T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t ht]
      exact w711317 _ _
    rw [hbs, List.eraseIdx_append_of_lt_length hlen _, List.eraseIdx_map,
      w340046 (w186301 hres hno T j hj I₀ E₀ s hpr t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
        (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)
        (w478324 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1))
        (w603241 T j hj I₀ E₀ s U₀ t)
        (w043404 T j hj I₀ E₀ s hres hno hpr U₀ t) w174800
        (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j) w088218 w523757 hπ,
      w347850 T j hj I₀ E₀ s U₀ hV t ht, w833602]
    refine w317617 _ ?_ _ _ _ hinv.w468255
    exact w947660.w879736 _ _
  · rw [hps, w389887.w107889]
    exact w183168 _ _ _ _ hπ hinv.w414394 w752585
  · rw [w174800, ← hinv.w987021]
    exact w188475
      (w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).center t))
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t)
      [w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)]
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ (t + 1))
      (w389887.w107889 _ E₀ t) j hinv.w385908 hidx
  · rw [hps]
    exact w760387

end w745360

end w027093

end w947660

end
