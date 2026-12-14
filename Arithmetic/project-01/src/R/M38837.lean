import Mathlib
import R.M25534
import R.M29553
import R.M42896
import R.M91027
import R.M06201
import R.M37205
import R.M50169
import R.M03579
import R.M28420
import R.M99844
import R.M87899
import R.M20838
import R.M91048
import R.M85715
import R.M16094
import R.M04777
import R.M83336
import R.M01475
import R.M07460
import R.M04054
import R.M19847
import R.M99152
import R.M94005
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

abbrev w723772 (T : w933046.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.v288993 L f).scheme ⟶ T.scheme :=
  pullback.fst T.w011900 (w719513 T.base L f)

abbrev w006709 (T : w933046.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.v288993 L f).scheme ⟶ Spec (CommRingCat.of L) :=
  pullback.snd T.w011900 (w719513 T.base L f)

private theorem w469526 {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id]
  simp

private theorem w847870 {X : Scheme.{u}} {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : w879862 E I M N)
    (hu : ∀ M' N' : X.IdealSheafData, w879862 E I M' N' → M = M' ∧ N = N') :
    w610157 E I = N := by
  have hex : ∃ q : X.IdealSheafData × X.IdealSheafData, w879862 E I q.1 q.2 :=
    ⟨(M, N), hs⟩
  have hch : w879862 E I hex.choose.1 hex.choose.2 := hex.choose_spec
  have hNN := (hu _ _ hch).2
  unfold w610157 w765570
  rw [dif_pos hex]
  exact hNN.symm

private theorem w999689 {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F) :
    w933046.mk k A p I m E = w933046.mk k A q J n F := by
  subst hp; subst hI; subst hm; subst hE; rfl

private theorem w490359 (F : w015599.{u}) (B : w933046.{u})
    {W U : w933046.{u}} (h : W = U) (g : W.scheme ⟶ B.scheme) (g' : U.scheme ⟶ B.scheme)
    (hg : HEq g g')
    (hh : w543961 g (F W).tow129261 (F B).tow129261) :
    w543961 g' (F U).tow129261 (F B).tow129261 := by
  subst h
  have hgg := eq_of_heq hg
  subst hgg
  exact hh

theorem w375303 {A B : Scheme.{u}} (e : A ≅ B) : w217395 A = w217395 B := by
  have hh := (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isHomeomorph
  rw [w778006, w778006]
  congr 1
  exact hh.topologicalKrullDim_eq

theorem w769515 {k : Type u} [Field k] {A B : Scheme.{u}} (e : A ≅ B)
    (s : B ⟶ Spec (CommRingCat.of k)) (J : B.IdealSheafData) (m : ℕ)
    (E : List B.IdealSheafData)
    (h : (w933046.mk k B s J m E).v225906) :
    (w933046.mk k A (e.hom ≫ s) (J.comap e.hom) m
      (E.map (fun D : B.IdealSheafData => D.comap e.hom))).v225906 := by
  have w387345 : AlgebraicGeometry.Smooth s := h.smooth
  have hqc : AlgebraicGeometry.QuasiCompact s := h.w004176
  exact
    { charZero := h.charZero
      w921582 := inferInstance
      w388907 := w393985 e J h.w388907
      one_le_mult := h.one_le_mult
      w004176 := inferInstance
      smooth := inferInstance
      w240350 := w506919 s e E h.w240350 }

theorem w045511 {T : w933046.{u}} (hT : T.v225906)
    {Y : Scheme.{u}} {g : Y ⟶ T.scheme} (hg : w376980 T g)
    (S : w424359 T g) :
    w376980 S.v171233 S.left := by
  intro B b pB w378386 EB hvalid w539633 Q a b' hpb A y
  refine hg B (b ≫ S.w057773) pB w378386 EB ?_ ?_ Q a (b' ≫ S.top) ?_ A y
  · exact
      { charZero := hvalid.charZero
        w921582 := hvalid.w921582
        w388907 := hvalid.w388907
        one_le_mult := hT.one_le_mult
        w004176 := hvalid.w004176
        smooth := hvalid.smooth
        w240350 := hvalid.w240350 }
  · rw [Category.assoc, S.w697370]
    exact w539633
  · exact hpb.paste_vert S.isPullback

theorem w530431 (hG : w649854.{u}) (T : w933046.{u})
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    w742683 T g k' q := by
  intro S E hE hV
  have : AlgebraicGeometry.Flat S.left := S.w752957
  obtain ⟨M, N, hMN⟩ := hG.w580795 S.v171233 S.valid
  have hu1 : ∀ M' N' : S.w916324.IdealSheafData,
      w879862 S.boundary S.ideal M' N' → M = M' ∧ N = N' :=
    fun M' N' h' => hG.w290690 S.v171233 S.valid M N M' N' hMN h'
  have h1 := w566906 S.left hMN
  have w250823 : w879862 E (S.ideal.comap S.left) (M.comap S.left)
      (N.comap S.left) := (w146479 hE _ _ _).1 h1
  have hu2 : ∀ M' N' : S.w137512.IdealSheafData,
      w879862 E (S.ideal.comap S.left) M' N' →
        M.comap S.left = M' ∧ N.comap S.left = N' :=
    fun M' N' h' => hG.w290690 (S.w401118 k' q E) hV (M.comap S.left)
      (N.comap S.left) M' N' w250823 h'
  rw [w847870 w250823 hu2, w847870 hMN hu1]

theorem w736854 (hG : w649854.{u}) (τ : w863653.{u})
    (T : w933046.{u}) (hT : T.v225906) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Flat g] (hg : w376980 T g) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    w662019 τ T g k' q := by
  intro S w898539 E hE w000491
  have : AlgebraicGeometry.Flat S.left := S.w752957
  exact w027423 hG.w657666 τ S.v171233 S.w137512 k'
    (S.top ≫ q) S.left E w898539 hE.symm w000491
    (fun B b pB w539633 w378386 EB w573381 Q a b' hpb A z =>
      w045511 hT hg S B b pB w378386 EB w573381 w539633 Q a b' hpb A z)

namespace w424359

theorem w803643 {T : w933046.{u}} {L : Type u} [Field L]
    {f : T.base →+* L} (S : w424359 T (w723772 T L f)) :
    IsPullback S.left (S.top ≫ w006709 T L f) S.w011900 (w719513 T.base L f) := by
  have h := S.isPullback.paste_vert
    (IsPullback.of_hasPullback T.w011900 (w719513 T.base L f))
  rw [S.w697370] at h
  exact h

end w424359

theorem w014105 (hG : w649854.{u}) (n : ℕ)
    (F w159262 : w015599.{u}) (hF : w398405 (fun d => d ≤ n) F w159262)
    (T : w933046.{u}) (hT : T.v225906) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    w967633 F n T (w723772 T L f) L (w006709 T L f) := by
  intro S w472461 E hE hV hd
  have w688830 : w376980 T (w723772 T L f) :=
    w257454 hG T hT L f
  have hsq : IsPullback S.left (S.top ≫ w006709 T L f) S.w011900
      (w719513 T.base L f) := w424359.w803643 S
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : S.w137512 ≅ pullback S.w011900 (w719513 T.base L f),
        e.hom ≫ pullback.fst S.w011900 (w719513 T.base L f) = S.left ∧
          e.hom ≫ pullback.snd S.w011900 (w719513 T.base L f) =
            S.top ≫ w006709 T L f :=
    ⟨hsq.isoPullback, hsq.isoPullback_hom_fst, hsq.isoPullback_hom_snd⟩
  have w993844 : e.inv ≫ S.left = pullback.fst S.w011900 (w719513 T.base L f) := by
    rw [← hfst, Iso.inv_hom_id_assoc]
  have w244060 : e.inv ≫ (S.top ≫ w006709 T L f) =
      pullback.snd S.w011900 (w719513 T.base L f) := by
    rw [← hsnd, Iso.inv_hom_id_assoc]
  have w607339 : ∀ A : S.w916324.IdealSheafData,
      (A.comap S.left).comap e.inv =
        A.comap (pullback.fst S.w011900 (w719513 T.base L f)) := by
    intro A
    have h : (A.comap S.left).comap e.inv = A.comap (e.inv ≫ S.left) := by simp
    rw [h, w993844]
  have w547959 : (S.ideal.comap (pullback.fst S.w011900 (w719513 T.base L f))).comap e.hom
      = S.ideal.comap S.left := by
    have h : (S.ideal.comap (pullback.fst S.w011900 (w719513 T.base L f))).comap e.hom
        = S.ideal.comap (e.hom ≫ pullback.fst S.w011900 (w719513 T.base L f)) := by simp
    rw [h, hfst]
  have w698132 : ∀ l : List S.w916324.IdealSheafData,
      List.map (fun D : S.w137512.IdealSheafData => D.comap e.inv)
          (List.map (fun D : S.w916324.IdealSheafData => D.comap S.left) l)
        = List.map (fun D : S.w916324.IdealSheafData =>
            D.comap (pullback.fst S.w011900 (w719513 T.base L f))) l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, w607339 a]
  have w074785 : ∀ l : List S.w137512.IdealSheafData,
      List.map (fun D : (pullback S.w011900 (w719513 T.base L f)).IdealSheafData =>
          D.comap e.hom) (List.map (fun D : S.w137512.IdealSheafData => D.comap e.inv) l)
        = l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, w469526 e a]
  have w544281 : S.v171233.dim ≤ n := le_trans S.dim_le hdim
  have w796634 : S.v171233.w498137 := (w933046.w078772 _).mpr w472461
  have w550553 : w933046.w189128 (S.v171233.v288993 L f).boundary
      (E.map (fun D : S.w137512.IdealSheafData => D.comap e.inv)) := by
    have h := w933046.w189128.map (fun D => D.comap e.inv) (by simp) hE
    rw [w698132] at h
    exact h
  have h0 := w769515 (k := L) e.symm (S.top ≫ w006709 T L f)
    (S.ideal.comap S.left) S.mult E hV
  simp only [Iso.symm_hom] at h0
  rw [w244060, w607339 S.ideal] at h0
  have w616323 : ((S.v171233.v288993 L f).w430183
      (E.map (fun D : S.w137512.IdealSheafData => D.comap e.inv))).v225906 := h0
  have w005108 : ((S.v171233.v288993 L f).w430183
      (E.map (fun D : S.w137512.IdealSheafData => D.comap e.inv))).dim ≤ n := by
    have hde : w217395 S.w137512 = w217395 (pullback S.w011900 (w719513 T.base L f)) :=
      w375303 e
    show w217395 (pullback S.w011900 (w719513 T.base L f)) ≤ n
    rw [← hde]
    exact hd
  have w735889 : ∀ y : ↥(pullback S.w011900 (w719513 T.base L f)),
      w900427 (S.ideal.comap (pullback.fst S.w011900 (w719513 T.base L f))) y
        ≤ (S.mult : ℕ∞) := by
    intro y
    have hy := S.w791884 hT w688830 w472461 (e.inv y)
    have h3 : w900427 ((S.ideal.comap S.left).comap e.symm.hom) y
        = w900427 (S.ideal.comap S.left) (e.symm.hom y) :=
      w602465 e.symm.hom _ y
    simp only [Iso.symm_hom] at h3
    rw [w607339 S.ideal] at h3
    rw [h3]
    exact hy
  have w736719 : ((S.v171233.v288993 L f).w430183
      (E.map (fun D : S.w137512.IdealSheafData => D.comap e.inv))).w498137 :=
    (w933046.w078772 _).mpr w735889
  have w275348 := hF.base_change S.v171233 S.valid w544281 w796634 L f
    (E.map (fun D : S.w137512.IdealSheafData => D.comap e.inv)) w550553 w616323 w005108 w736719
  have w631905 : ((((S.v171233.v288993 L f).w430183
        (E.map (fun D : S.w137512.IdealSheafData => D.comap e.inv))).w140027
        S.w137512 (S.top ≫ w006709 T L f) e.hom).w430183 E)
      = S.w401118 L (w006709 T L f) E :=
    w999689 rfl w547959 rfl rfl
  have w729050 : w933046.w189128
      ((((S.v171233.v288993 L f).w430183
        (E.map (fun D : S.w137512.IdealSheafData => D.comap e.inv))).w140027
        S.w137512 (S.top ≫ w006709 T L f) e.hom)).boundary E := by
    show w933046.w189128
      (List.map (fun D : (pullback S.w011900 (w719513 T.base L f)).IdealSheafData =>
        D.comap e.hom) (E.map (fun D : S.w137512.IdealSheafData => D.comap e.inv))) E
    rw [w074785]
    exact w933046.w189128.v419109 E
  have w356534 : (((((S.v171233.v288993 L f).w430183
        (E.map (fun D : S.w137512.IdealSheafData => D.comap e.inv))).w140027
        S.w137512 (S.top ≫ w006709 T L f) e.hom)).w430183 E).v225906 := by
    rw [w631905]
    exact hV
  have w285257 : (((((S.v171233.v288993 L f).w430183
        (E.map (fun D : S.w137512.IdealSheafData => D.comap e.inv))).w140027
        S.w137512 (S.top ≫ w006709 T L f) e.hom)).w430183 E).dim ≤ n := hd
  have w087746 : (((((S.v171233.v288993 L f).w430183
        (E.map (fun D : S.w137512.IdealSheafData => D.comap e.inv))).w140027
        S.w137512 (S.top ≫ w006709 T L f) e.hom)).w430183 E).w498137 := by
    rw [w631905]
    exact (w933046.w078772 _).mpr
      (fun y => S.w791884 hT w688830 w472461 y)
  have w542649 : AlgebraicGeometry.Smooth e.hom := inferInstance
  have w469818 : AlgebraicGeometry.Surjective e.hom := inferInstance
  have hstrict := @w398405.w534293 (fun d => d ≤ n) F w159262 hF
    ((S.v171233.v288993 L f).w430183
      (E.map (fun D : S.w137512.IdealSheafData => D.comap e.inv)))
    w616323 w005108 w736719 S.w137512 (S.top ≫ w006709 T L f) e.hom w542649 w469818 hsnd E w729050
    w356534 w285257 w087746
  have hres := w275348.w346064 hstrict
  rw [hfst] at hres
  exact w490359 F S.v171233 w631905 S.left S.left HEq.rfl hres

theorem w385136 (hG : w649854.{u}) (τ : w863653.{u}) (n : ℕ)
    (F w159262 : w015599.{u}) (hF : w398405 (fun d => d ≤ n) F w159262)
    (T : w933046.{u}) (hT : T.v225906) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    w723206 τ F n T (w723772 T L f) L (w006709 T L f) := by
  have w947021 : AlgebraicGeometry.Flat (w723772 T L f) :=
    inferInstanceAs
      (AlgebraicGeometry.Flat (pullback.fst T.w011900 (w719513 T.base L f)))
  exact ⟨w014105 hG n F w159262 hF T hT hdim L f, w947021,
    w736854 hG τ T hT (w723772 T L f)
      (w257454 hG T hT L f) L (w006709 T L f),
    w530431 hG T (w723772 T L f) L (w006709 T L f),
    w257454 hG T hT L f⟩

end w947660

end
