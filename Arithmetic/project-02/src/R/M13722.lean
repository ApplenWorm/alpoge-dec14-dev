import Mathlib
import R.M25534
import R.M73586
import R.M61719
import R.M97060
import R.M72361
import R.M09307
import R.M37355
import R.M69892
import R.M26590
import R.M29553
import R.M29073
import R.M28894
import R.M84508
import R.M64734
import R.M40628
import R.M50573
import R.M16510
import R.M17658
import R.M21671
import R.M11020
import R.M99909
import R.M80962
import R.M77607
import R.M10459
import R.M22405
import R.M10864
import R.M13973
import R.M91027
import R.M67285
import R.M44920
import R.M38711
import R.M30102
import R.M49707
import R.M87560
import R.M20838
import R.M81686
import R.M85715
import R.M09311
import R.M44489
import R.M11996
import R.M47791
import R.M20382
import R.M37858
import R.M85040
import R.M86199
import R.M17238
import R.M23214
import R.M97270
import R.M62783
import R.M29989
import R.M37521
import R.M95533
import R.M96559
import R.M47902
import R.M30253
import R.M15555
import R.M92732
import R.M76523
import R.M35643
import R.M05647
import R.M24361
import R.M82749
import R.M47130
import R.M62695
import R.M79498
import R.M31461
import R.M22408
import R.M44925
import R.M17476
import R.M01475
import R.M88987
import R.M04054
import R.M49967
import R.M47355
import R.M19847
import R.M99152
import R.M25883
import R.M16639
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace w947660.w310791

theorem w095965 : w028962.{u} :=
  w643785 w083098.{u} w321189.{u}

theorem w890164 : w541426.{u} := by
  apply w947660.w447287

theorem w343685 : w938805.w028944.{u} := by
  rw [w938805.w933108]
  intro T hV Y q h w387345 hqc hq
  have : AlgebraicGeometry.Smooth h := w387345
  have : AlgebraicGeometry.QuasiCompact q := hqc
  exact w933046.w987641 T hV Y q h hq

theorem w279716 : w894219.w108484.{u} := by
  unfold w947660.w894219.w108484
  intros
  apply w933046.w964978
  all_goals assumption

theorem w890970 : w894219.w698680.{u} := by
  intro T L _ _ f hV y
  have : CharZero T.base := f.charZero
  cases hV
  have : AlgebraicGeometry.Smooth T.w011900 := by assumption
  exact w947660.w753710 T.w011900 (CommRingCat.ofHom f) T.ideal y

private theorem w996727
    {k L : Type u} [Field k] [Field L]
    {X Y : Scheme.{u}} (w043532 : X ⟶ Spec (CommRingCat.of k))
    (w864074 : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth w043532] [AlgebraicGeometry.Smooth w864074]
    (f : k →+* L) (q : Y ⟶ X)
    (hq : IsPullback q w864074 w043532 (w719513 k L f))
    (I : X.IdealSheafData) (r : ℕ) :
    w636749 L w864074 r (I.comap q)
      = (w636749 k w043532 r I).comap q := by
  have hspec : w719513 k L f = Spec.map (CommRingCat.ofHom f) := rfl
  rw [hspec] at hq
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : Y ≅ pullback w043532 (Spec.map (CommRingCat.ofHom f)),
        e.hom ≫ pullback.fst w043532 (Spec.map (CommRingCat.ofHom f)) = q ∧
          e.hom ≫ pullback.snd w043532 (Spec.map (CommRingCat.ofHom f)) = w864074 :=
    ⟨hq.isoPullback, hq.isoPullback_hom_fst, hq.isoPullback_hom_snd⟩
  clear hq
  subst hfst
  subst hsnd
  have : AlgebraicGeometry.Smooth e.hom := inferInstance
  have key := w737299 w043532 (CommRingCat.ofHom f) r I
  have h2 := w042610 L
      (pullback.snd w043532 (Spec.map (CommRingCat.ofHom f))) e.hom r
      (I.comap (pullback.fst w043532 (Spec.map (CommRingCat.ofHom f))))
  have hc1 : I.comap (e.hom ≫ pullback.fst w043532 (Spec.map (CommRingCat.ofHom f)))
      = (I.comap (pullback.fst w043532 (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have w009678 : (w636749 k w043532 r I).comap
        (e.hom ≫ pullback.fst w043532 (Spec.map (CommRingCat.ofHom f)))
      = ((w636749 k w043532 r I).comap
          (pullback.fst w043532 (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  rw [hc1, w009678, h2, key]

theorem w234573 : w367213.{u} := by
  unfold w367213
  intros
  apply w996727 <;> assumption

theorem w543566 (T : w933046.{u}) (hV : T.v225906)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (T.v288993 K f).w011900)
    (hB : T.w634298 hV.w921582) :
    (T.v288993 K f).w634298 hft := by
  have : CharZero T.base := f.charZero
  have w974165 : AlgebraicGeometry.LocallyOfFiniteType T.w011900 := hV.w921582
  have w387345 : AlgebraicGeometry.Smooth T.w011900 := by
    clear hB
    cases hV
    assumption
  have w661649 : AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd T.w011900
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f))) := hft
  have hB' : w947660.w308203 T.base T.w011900 T.ideal T.mult := hB
  have hgoal : w947660.w308203 K
      (CategoryTheory.Limits.pullback.snd T.w011900
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))
      (T.ideal.comap (CategoryTheory.Limits.pullback.fst T.w011900
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))) T.mult := by
    apply w947660.w238461
    intro i hi
    rw [w947660.w737299 (L := K) T.w011900
        (CommRingCat.ofHom f) i T.ideal,
      ← AlgebraicGeometry.Scheme.IdealSheafData.w074049,
      ← AlgebraicGeometry.Scheme.IdealSheafData.w074049]
    apply AlgebraicGeometry.Scheme.IdealSheafData.comap_mono
    exact w947660.w308203.v049081 T.base T.w011900 hB' hi
  exact hgoal

theorem w270318 : w266125.w661394.{u} := by
  intro T hV
  have key : ∀ L : List T.scheme.IdealSheafData,
      w933046.w189128 T.boundary L → (T.w430183 L).v225906 := by
    intro L hL
    have hL' := hL.symm
    apply w933046.w855075 <;> assumption
  rw [w302673.w089072]
  apply key
  rw [w933046.w384787]
  simp [w933046.w063304, List.filter_filter]
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem w837390 {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    w947660.w265407 ((⊤ : X.IdealSheafData) :: L) = w947660.w265407 L := by
  simp [w947660.w265407]

private theorem w765999 {X : Scheme.{u}}
    {D : X.IdealSheafData} (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    w947660.w265407 (D :: L) = D :: w947660.w265407 L := by
  simp [w947660.w265407, hD]

private theorem w212906 {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤)
    (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (R : List Y.IdealSheafData) (L : List X.IdealSheafData) :
    w947660.w265407 (List.map f (List.filter p L) ++ R)
      = w947660.w265407 (List.map f L ++ R) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
      by_cases w105227 : p D = true
      · rw [List.filter_cons, if_pos w105227, List.map_cons, List.map_cons,
          List.cons_append, List.cons_append]
        by_cases w162464 : f D = ⊤
        · rw [w162464, w837390, w837390]
          exact ih
        · rw [w765999 w162464, w765999 w162464, ih]
      · have w012884 : D = ⊤ := hp D (by simpa using w105227)
        rw [List.filter_cons, if_neg w105227, List.map_cons, List.cons_append, w012884, hf,
          w837390]
        exact ih

private theorem w306340 {X : Scheme.{u}}
    (d : w389887 X) (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (L : List X.IdealSheafData) (i : ℕ) :
    w947660.w265407 (d.w512112 (List.filter p L) i)
      = w947660.w265407 (d.w512112 L i) := by
  rw [w389887.w905246 d (List.filter p L) i,
    w389887.w905246 d L i]
  exact w212906 (d.v412612 i)
    (d.w141107 i) p hp (d.w512112 [] i) L

theorem w964622 (T : w933046.{u}) (_hV : T.v225906)
    (d : w389887 T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ)
    (h : d.w817765 T.w011900 I m (w302673.v064459 T).boundary) :
    d.w817765 T.w011900 I m T.boundary := by
  refine ⟨h.w133838, h.w425098, h.w402044, ?_⟩
  intro i hi
  have key : w947660.w265407 (d.w512112 (w302673.v064459 T).boundary i)
      = w947660.w265407 (d.w512112 T.boundary i) := by
    rw [w302673.w157466]
    refine w306340 d _ ?_ T.boundary i
    intro D hD
    simpa using hD
  exact w958697 _ _ _ _ key (h.w164846 i hi)

theorem w076387 : w266125.w713490.{u} := by
  intro T hV d h
  exact w964622 T hV d T.ideal T.mult h

theorem w587737 : w941049.{u} := by
  intro k _ W p N μ Mem Z h
  exact w947660.w082766.v492451 (fun z _ => (h z).choose)
    (fun z _ => (h z).choose_spec.1) (fun z _ => (h z).choose_spec.2)

theorem w640633 : w330927.{u} := by
  unfold w947660.w330927
  intros
  exact w947660.w062436 _ _ _
      (w947660.w570192 _ _ (by assumption)) _
      (List.mem_singleton_self _)

theorem w329263 : w337546.w859371.{u} :=
  w928229 w640633.{u}

theorem w397654 : w329855.{u} := by
  unfold w329855
  intros
  apply w947660.w636910.w091582
  assumption

private theorem w765140 (htf : w028962.{u})
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : w947660.w196291 I m) :
    w947660.w829169 k p (w947660.w460834 k p I m) (w947660.w827359 m) := by
  apply w947660.w580311
  rw [w947660.w716219, w947660.w338057]
  exact htf.w857127 k X p I m hm hmax
    (w947660.w827359 m) (w947660.w653332 m)

theorem w502228 (htf : w028962.{u}) :
    w337546.w234254.{u} := by
  unfold w947660.w337546.w234254
  intros
  apply w765140 htf
  all_goals assumption

theorem w239724 (T : w933046.{u}) (hV : T.v225906)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hD : w208929 T.w011900 (Scheme.Hom.ker e)) :
    (T.w430183 [Scheme.Hom.ker e]).v225906 := by
  have w387345 : AlgebraicGeometry.Smooth T.w011900 := by
    cases hV
    assumption
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have w937731 : w947660.w059955 T.w011900 [Scheme.Hom.ker e] :=
    w947660.w570192 T.w011900 (Scheme.Hom.ker e) hD
  cases hV
  constructor <;> assumption

private theorem w526731 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    w947660.w266125.w576231 L = w947660.w933046.w063304 L := by
  unfold w947660.w266125.w576231 w947660.w933046.w063304
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem w819222 (S : w947660.w933046.{u})
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q] :
    w947660.w266125.w707686 S q = w947660.w535969.w016908 S q := by
  unfold w947660.w266125.w707686 w947660.w535969.w016908
  rw [w526731]
  rfl

theorem w924166 (hinv : w863653.{u}) (P : ℕ → Prop)
    (A : ℕ → w015599.{u}) :
    w266125.w031304 hinv P A := by
  unfold w947660.w266125.w031304
  intro w254445 w660186 w006444 w223311 hmono B hspec hshift T T' w790002 w918001 S hV hO w544281 H hH w643418 w372514
    X' q w387345 hV' w005108 w837062 w966413
  have : AlgebraicGeometry.Smooth q := w387345
  have heq : w947660.w266125.w707686 S q = w947660.w535969.w016908 S q :=
    w819222 S q
  have hV2 : (w947660.w535969.w016908 S q).v225906 := by
    rw [← heq]; exact hV'
  have w285257 : (w947660.w535969.w016908 S q).dim ≤ T'.dim := by
    rw [← heq]; exact w005108
  have w775326 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (w947660.w535969.w016908 S q).w011900],
      w947660.w636910 (w947660.w535969.w016908 S q).base
        (w947660.w535969.w016908 S q).w011900 (w947660.w535969.w016908 S q).ideal
        (w947660.w535969.w016908 S q).mult (H.comap q) := by
    intro inst
    have w567387 : AlgebraicGeometry.LocallyOfFiniteType
        (w947660.w266125.w707686 S q).w011900 := inst
    exact w947660.w266125.w006062 heq.symm inst w567387
      (H.comap q) (H.comap q) HEq.rfl w837062
  have w083102 : w947660.w059955 (w947660.w535969.w016908 S q).w011900
      [H.comap q] :=
    w947660.w266125.w525880 heq.symm [H.comap q] [H.comap q]
      HEq.rfl w966413
  have w137697 := w947660.w266125.w170106.{u, u} w254445
    w660186 w006444 w223311 hinv P hmono A B hspec hshift T T' w790002 w918001 S hV hO w544281 w372514 H hH w643418 q hV2
    w285257 w775326 w083102
  have w424931 : (w947660.w302673.w172145 hinv T'
        (w947660.w266125.w026138 A T')
        (w947660.w266125.w707686 S q) (H.comap q)).w134221.tow129261
      = (w947660.w302673.w172145 hinv T' (w947660.w266125.w026138 A T')
        (w947660.w535969.w016908 S q) (H.comap q)).w134221.tow129261 :=
    eq_of_heq (w947660.w266125.w859951 hinv T'
      (w947660.w266125.w026138 A T') heq (H.comap q) (H.comap q) HEq.rfl)
  exact Eq.mpr (congrArg (fun z => w947660.w543961 q z
    (w947660.w302673.w172145 hinv T (w947660.w266125.w026138 A T) S
      H).w134221.tow129261) w424931) w137697

theorem w717569 : w938805.w223084.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact w947660.w394482.w848244.{u}
  · exact w947660.w394482.w594257
  · exact w947660.w394482.w167590
  · intro V W f hf hN hdim
    have : AlgebraicGeometry.Etale f := hf
    have : AlgebraicGeometry.IsLocallyNoetherian W := hN
    exact w947660.w535270 f hdim
  · exact w947660.w394482.w869912
  · exact w947660.w394482.w669950.{u}
  · exact w947660.w394482.w637613
  · exact w890164.{u}
  · exact w947660.w394482.w414253
  · intro T hV Y q h w387345 hqc hq
    have : AlgebraicGeometry.Smooth h := w387345
    have : AlgebraicGeometry.QuasiCompact q := hqc
    exact w933046.w987641 T hV Y q h hq

theorem w421288 : w309387.{u} :=
  w947660.w938805.w440411.{u} w095965.{u} w947660.w581410.{u}
    w343685.{u}

theorem w568854 (P : ℕ → Prop) : w496400.{u} P := by
  unfold w947660.w496400
  intro T L _ _ f hV hP hO hB
  have : CharZero T.base := f.charZero
  refine ⟨w933046.w964978 T hV L f, ?_, ?_, ?_⟩
  · rw [w933046.w927643 T hV L f]
    exact hP
  · intro y
    have w387345 : AlgebraicGeometry.Smooth T.w011900 := by
      cases hV
      assumption
    have := w387345
    have key := w947660.w753710 (k := T.base) (L := L) T.w011900
      (CommRingCat.ofHom f) T.ideal y
    exact key.trans_le (hO _)
  · intro hft
    exact w543566 T hV L f hft (hB _)

theorem w631296 (hinv : w863653.{u}) (n : ℕ)
    (A : ℕ → w015599.{u}) (L : w015599.{u})
    (w157548 : ∀ j : ℕ, w883508 (fun d => d ≤ n) j (A j) L) :
    w266125.w309387 hinv (fun d => d ≤ n) A := by
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ n → a ≤ n := fun _ _ hab hb => le_trans hab hb
  have w254445 : w309387.{u} := w421288
  have w660186 : w938805.w223084.{u} := w717569
  have hopen : ∀ (k : Type u) [Field k], w947660.w403593 k :=
    fun k inst => @w947660.w468520 k inst
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T h i hi
    exact w947660.w180780.w433338 w254445 hinv (fun d => d ≤ n) hmono A L
      w157548 T h i hi
  · intro T h w098827 i hi
    exact w947660.w180780.w297319 w254445 hopen hinv
      (fun d => d ≤ n) hmono A L w157548 T h w098827 i hi
  · intro T h
    exact w947660.w058008.w405684 w254445 w660186 hinv
      (fun d => d ≤ n) hmono A L w157548
      (w502228 w095965.{u}) w329263.{u} T h
  · intro T h w700477 w098827 Y q e w429416 _hq hD J w638916 w513829
    have : AlgebraicGeometry.IsClosedImmersion e := w429416
    exact w947660.w461099.w857629 w254445 w660186 hinv
      (fun d => d ≤ n) hmono A L w157548 T h w700477 w098827 e hD J w513829
      (w239724 T h.valid e hD)
  · intro T h
    exact w947660.w180780.w097300 w254445 hinv (fun d => d ≤ n) hmono
      A L w157548 T h

theorem w877687 (hinv : w863653.{u}) (P : ℕ → Prop)
    (A : ℕ → w015599.{u}) :
    w266125.w189318 hinv P A := by
  unfold w947660.w266125.w189318
  intro T h d hd
  have w573381 : T.v225906 := h.valid
  have hcz : CharZero T.base := by
    cases w573381
    assumption
  have w387345 : AlgebraicGeometry.Smooth T.w011900 := by
    cases w573381
    assumption
  have w974165 : AlgebraicGeometry.LocallyOfFiniteType T.w011900 := w573381.w921582
  have hsurj : AlgebraicGeometry.Surjective (w947660.w461099.w830995 T w573381) :=
    w947660.w266125.w543806 w095965.{u} T h
  have w642795 : w947660.w266125.w976215
      (w947660.w461099.w830995 T w573381) :=
    w947660.w682550.w184112 T w573381
  have w098827 : 1 ≤ w947660.w461099.w821039 T := w947660.w653332 T.mult
  have w254445 : w309387.{u} := w421288
  have w378092 := w947660.w266125.w092771 hinv A w254445 T h d hd
  have hmax : w947660.w196291 T.ideal T.mult :=
    ⟨(w947660.w152092 T.ideal T.mult).2 h.w916535, h.w518603⟩
  have key := w947660.w851175 hinv P A T h w642795 w098827 d hd w378092.1 w378092.2
    (fun D i hi =>
      w947660.w266125.w638238 hinv A T h d D i hi)
  have w797189 : w947660.w461099.w029786 T w573381
      = w947660.w460834 T.base T.w011900 T.ideal T.mult :=
    w947660.w461099.w447893 T w573381
  have htm : w947660.w461099.w821039 T = w947660.w827359 T.mult := rfl
  have w362322 : d.w817765 T.w011900 (w947660.w460834 T.base T.w011900 T.ideal T.mult)
      (w947660.w827359 T.mult) T.boundary := by
    rw [← w797189, ← htm]
    exact key
  exact ((w095965.{u}.w677282 T.base T.scheme T.w011900 T.ideal T.mult
    w573381.one_le_mult hmax T.boundary d).1).mpr w362322

private theorem w033435 (P : ℕ → Prop) :
    w266125.w217870.{u} P := by
  intro T h
  exact ⟨w266125.w543806 w095965.{u} T h,
    w266125.w646261 T h⟩

private theorem w242368
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hf : P f) :
    P (pullback.snd f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g) hf

private theorem w101477
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hg : P g) :
    P (pullback.fst f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g).flip hg

theorem w151765
    (hinv : w863653.{u}) (n : ℕ) (A : ℕ → w015599.{u})
    (L : w015599.{u})
    (w157548 : ∀ j : ℕ, w883508 (fun d => d ≤ n) j (A j) L)
    (T : w933046.{u}) (hV : T.v225906) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.v288993 K f).scheme.IdealSheafData)
    (hE : w933046.w189128 (T.v288993 K f).boundary E')
    (hV' : ((T.v288993 K f).w430183 E').v225906)
    (hP' : ((T.v288993 K f).w430183 E').dim ≤ n) :
    w095652 (pullback.fst T.w011900 (w719513 T.base K f))
      (w266125.w871997 hinv A
        ((T.v288993 K f).w430183 E')).tow129261
      (w266125.w871997 hinv A T).tow129261 := by
  have hcz : CharZero T.base := f.charZero
  have w387345 : AlgebraicGeometry.Smooth T.w011900 := by
    cases hV
    assumption
  have w375789 : AlgebraicGeometry.Flat (w719513 T.base K f) := inferInstance
  have w947021 : AlgebraicGeometry.Flat
      (pullback.fst T.w011900 (w719513 T.base K f)) :=
    w101477 (P := @AlgebraicGeometry.Flat.{u}) _ _ w375789
  have w719646 : ∀ x : ↥((T.v288993 K f).w430183 E').scheme,
      w900427 ((T.v288993 K f).w430183 E').ideal x
        = w900427 T.ideal ((pullback.fst T.w011900 (w719513 T.base K f)) x) :=
    w947660.w753710 T.w011900 (CommRingCat.ofHom f) T.ideal
  have w319633 : w185976 ((T.v288993 K f).w430183 E').ideal
      ((T.v288993 K f).w430183 E').mult
      = (pullback.fst T.w011900 (w719513 T.base K f)) ⁻¹' w185976 T.ideal T.mult :=
    w947660.w770519 T.w011900 (CommRingCat.ofHom f) T.ideal T.mult
  have w538962 : ∀ x : ↥((T.v288993 K f).w430183 E').scheme,
      w900427 ((T.v288993 K f).w430183 E').ideal x
        ≤ ((((T.v288993 K f).w430183 E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [w719646 x]
    exact hO _
  by_cases hemp : w185976 T.ideal T.mult = ∅
  · have w696604 : w185976 ((T.v288993 K f).w430183 E').ideal
        ((T.v288993 K f).w430183 E').mult = ∅ := by
      rw [w319633, hemp]
      exact Set.preimage_empty
    refine w947660.w095652.w991559 _ _ _ ?_ ?_
    · exact w947660.w266125.w816527 hinv (fun d => d ≤ n) A
        ((T.v288993 K f).w430183 E') hV' hP' w538962 w696604
    · exact w947660.w266125.w816527 hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have w713276 : (w185976 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : w266125.v724991 (fun d => d ≤ n) T := ⟨hP, hO, w713276, hV⟩
    have w376054 : (w185976 ((T.v288993 K f).w430183 E').ideal
        ((T.v288993 K f).w430183 E').mult).Nonempty := by
      rw [w319633]
      exact Set.Nonempty.preimage w713276
        (w947660.w894219.w564957 T K f).1
    have w749143 : w266125.v724991 (fun d => d ≤ n)
        ((T.v288993 K f).w430183 E') := ⟨hP', w538962, w376054, hV'⟩
    have w913845 : (w947660.w302673.v064459 T).v225906 := w270318.{u} T hV
    have w373709 : w266125.v724991 (fun d => d ≤ n) (w947660.w302673.v064459 T) :=
      hyp.w270318 w270318.{u}
    have w968010 : w947660.w302673.v064459 ((T.v288993 K f).w430183 E')
        = (w947660.w302673.v064459 T).v288993 K
            (w947660.w894219.w513796 T K f) :=
      w947660.w894219.w906919 T K f E' hE
    have w394223 : w266125.v724991 (fun d => d ≤ n)
        ((w947660.w302673.v064459 T).v288993 K
          (w947660.w894219.w513796 T K f)) := by
      rw [← w968010]
      exact w749143.w270318 w270318.{u}
    have w946818 : ((w947660.w302673.v064459 T).v288993 K
        (w947660.w894219.w513796 T K f)).v225906 := w394223.valid
    have w675665 : (w947660.w461099.w679634
        ((w947660.w302673.v064459 T).v288993 K
          (w947660.w894219.w513796 T K f)) w946818).v225906 :=
      w947660.w180780.w469634 w421288 (fun d => d ≤ n) _ w394223
    have w553929 : (w947660.w461099.w679634 (w947660.w302673.v064459 T)
        w913845).v225906 :=
      w947660.w180780.w469634 w421288 (fun d => d ≤ n) _ w373709
    have w040145 : ((w947660.w461099.w679634 (w947660.w302673.v064459 T)
        w913845).v288993 K
          (w947660.w894219.w810483 (w947660.w302673.v064459 T) w913845 K
            (w947660.w894219.w513796 T K f))).v225906 :=
      w933046.w964978 _ w553929 K
        (w947660.w894219.w810483 (w947660.w302673.v064459 T) w913845 K
          (w947660.w894219.w513796 T K f))
    have w446003 : AlgebraicGeometry.IsNoetherian
        (w947660.w461099.w679634
          ((w947660.w302673.v064459 T).v288993 K
            (w947660.w894219.w513796 T K f)) w946818).scheme := w675665.v980632
    have w929843 : AlgebraicGeometry.IsNoetherian
        ((w947660.w461099.w679634 (w947660.w302673.v064459 T) w913845).v288993 K
          (w947660.w894219.w810483 (w947660.w302673.v064459 T) w913845 K
            (w947660.w894219.w513796 T K f))).scheme := w040145.v980632
    have w821327 : AlgebraicGeometry.QuasiCompact
        (w947660.w461099.w830995
          ((w947660.w302673.v064459 T).v288993 K
            (w947660.w894219.w513796 T K f)) w946818) := by
      constructor
      intro U hU w315701
      have hns : TopologicalSpace.NoetherianSpace
          ↥(w947660.w461099.w679634
            ((w947660.w302673.v064459 T).v288993 K
              (w947660.w894219.w513796 T K f)) w946818).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have w896435 : AlgebraicGeometry.QuasiCompact
        ((w947660.w461099.w679634 (w947660.w302673.v064459 T) w913845).v288993 K
          (w947660.w894219.w810483 (w947660.w302673.v064459 T) w913845 K
            (w947660.w894219.w513796 T K f))).w011900 := by
      constructor
      intro U hU w315701
      have hns : TopologicalSpace.NoetherianSpace
          ↥((w947660.w461099.w679634 (w947660.w302673.v064459 T)
              w913845).v288993 K
            (w947660.w894219.w810483 (w947660.w302673.v064459 T) w913845 K
              (w947660.w894219.w513796 T K f))).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have w841135 : AlgebraicGeometry.QuasiCompact
        (pullback.snd
          (w947660.w461099.w830995
            ((w947660.w302673.v064459 T).v288993 K
              (w947660.w894219.w513796 T K f)) w946818)
          (w947660.w894219.w810148 (w947660.w302673.v064459 T) w913845 K
            (w947660.w894219.w513796 T K f))) :=
      w242368 (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
        w821327
    have w821873 : AlgebraicGeometry.Etale
        (pullback.snd
          (w947660.w461099.w830995
            ((w947660.w302673.v064459 T).v288993 K
              (w947660.w894219.w513796 T K f)) w946818)
          (w947660.w894219.w810148 (w947660.w302673.v064459 T) w913845 K
            (w947660.w894219.w513796 T K f))) :=
      w242368 (P := @AlgebraicGeometry.Etale.{u}) _ _
        inferInstance
    have w438205 : ((w947660.w461099.w679634 (w947660.w302673.v064459 T)
        w913845).v288993 K
          (w947660.w894219.w810483 (w947660.w302673.v064459 T) w913845 K
            (w947660.w894219.w513796 T K f))).dim ≤ (T.v288993 K f).dim := by
      rw [w933046.w927643 _ w553929, w933046.w927643 T hV]
      have h1 := w947660.w682550.w604523 (w947660.w302673.v064459 T) w913845
      rw [w947660.w302673.w371956] at h1
      exact h1
    have w317820 := w947660.w535270
      (pullback.snd
        (w947660.w461099.w830995
          ((w947660.w302673.v064459 T).v288993 K
            (w947660.w894219.w513796 T K f)) w946818)
        (w947660.w894219.w810148 (w947660.w302673.v064459 T) w913845 K
          (w947660.w894219.w513796 T K f)))
      w040145.w658591
    exact w947660.w894219.w633888
      w421288 w717569 (w502228 w095965.{u})
      w329263.{u} w234573.{u} w279716.{u} w890970.{u}
      w947660.w894219.w942129.{u} hinv (fun d => d ≤ n)
      (fun _ _ hab hb => le_trans hab hb) A L w157548 (w568854 (fun d => d ≤ n))
      (w631296 hinv n A L w157548) (w877687 hinv (fun d => d ≤ n) A)
      (w033435 (fun d => d ≤ n)) w270318.{u} w076387.{u}
      T hV hP hO K f E' hE hV' hP' w438205
      (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ w841135 w896435)
      (le_trans w317820 w438205)

private theorem w852877
    (hinv : w863653.{u}) (P : ℕ → Prop) (A : ℕ → w015599.{u})
    (w827350 : w266125.w309387 hinv P A)
    (w424745 : w266125.w189318 hinv P A)
    (S : w933046.{u}) (hS : w266125.v724991 P S) :
    ∀ i < (w266125.w871997 hinv A S).tow129261.length,
      (w266125.w871997 hinv A S).tow129261.center i ≠ ⊤ := by
  obtain ⟨d, hpb, heq⟩ :=
    w947660.w266125.w541448 w827350 w424745 w270318.{u}
      w076387.{u} S hS
  rw [heq]
  exact hpb.w602709
    (w827350.w263337 _ (hS.w270318 w270318.{u}))

theorem w545506
    (hinv : w863653.{u}) (n : ℕ) (A : ℕ → w015599.{u})
    (L : w015599.{u})
    (w157548 : ∀ j : ℕ, w883508 (fun d => d ≤ n) j (A j) L)
    (T : w933046.{u}) (hV : T.v225906) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.v288993 K f).scheme.IdealSheafData)
    (hE : w933046.w189128 (T.v288993 K f).boundary E')
    (hV' : ((T.v288993 K f).w430183 E').v225906)
    (hP' : ((T.v288993 K f).w430183 E').dim ≤ n)
    (w494166 : ∀ x : ↥((T.v288993 K f).w430183 E').scheme,
      w900427 ((T.v288993 K f).w430183 E').ideal x ≤ (T.mult : ℕ∞)) :
    w543961 (pullback.fst T.w011900 (w719513 T.base K f))
      (w266125.w871997 hinv A
        ((T.v288993 K f).w430183 E')).tow129261
      (w266125.w871997 hinv A T).tow129261 := by
  have hstrict := w151765 hinv n A L w157548 T hV hP hO K f
    E' hE hV' hP'
  have w098827 : ((T.v288993 K f).w430183 E').mult = T.mult := by
    rw [w933046.w754767, w933046.w445371]
  have w547959 : ((T.v288993 K f).w430183 E').ideal
      = T.ideal.comap (pullback.fst T.w011900 (w719513 T.base K f)) := by
    rw [w933046.w312385, w933046.w013492]
  have w087399 : ∀ x : ↥((T.v288993 K f).w430183 E').scheme,
      w900427 ((T.v288993 K f).w430183 E').ideal x
        ≤ ((((T.v288993 K f).w430183 E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [w098827]
    exact w494166 x
  by_cases hemp : w947660.w185976 ((T.v288993 K f).w430183 E').ideal
      ((T.v288993 K f).w430183 E').mult = ∅
  · have hlen' : (w266125.w871997 hinv A
        ((T.v288993 K f).w430183 E')).length = 0 :=
      w947660.w266125.w816527 hinv (fun d => d ≤ n) A
        ((T.v288993 K f).w430183 E') hV' hP' w087399 hemp
    have w180411 : w947660.w185976
        (T.ideal.comap (pullback.fst T.w011900 (w719513 T.base K f))) T.mult = ∅ := by
      rw [w547959, w098827] at hemp
      exact hemp
    have : AlgebraicGeometry.Surjective (pullback.fst T.w011900 (w719513 T.base K f)) :=
      w947660.w894219.w564957 T K f
    have w871108 : w947660.w185976 T.ideal T.mult = ∅ :=
      w947660.w816973
        (pullback.fst T.w011900 (w719513 T.base K f)) T.ideal T.mult w180411
    have hlen : (w266125.w871997 hinv A T).length = 0 :=
      w947660.w266125.w816527 hinv (fun d => d ≤ n) A T hV hP hO
        w871108
    exact w947660.w775370 _ _ _ hlen' hlen
  · have w700578 : w266125.v724991 (fun d => d ≤ n)
        ((T.v288993 K f).w430183 E') :=
      ⟨hP', w087399, Set.nonempty_iff_ne_empty.mpr hemp, hV'⟩
    have hct := w852877 hinv (fun d => d ≤ n) A
      (w631296 hinv n A L w157548) (w877687 hinv (fun d => d ≤ n) A)
      ((T.v288993 K f).w430183 E') w700578
    exact (hstrict.w460277).v230986
      (w947660.w129261.w006192 _ hct)

private theorem w276235 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    w947660.w933046.w063304 (w947660.w933046.w063304 L)
      = w947660.w933046.w063304 L := by
  simp [w947660.w933046.w063304, List.filter_filter]

private theorem w126200 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    w947660.w933046.w189128 (w947660.w266125.w576231 L) L := by
  rw [w947660.w933046.w384787, w526731]
  exact w276235 L

private theorem w882469 (S : w947660.w933046.{u})
    (E F : List S.scheme.IdealSheafData)
    (hV : (S.w430183 E).v225906)
    (hFE : w947660.w933046.w189128 F E) :
    (S.w430183 F).v225906 := by
  have hEF : w947660.w933046.w189128 E F := hFE.symm
  have h2 : ((S.w430183 E).w430183 F).v225906 := by
    apply w947660.w933046.w855075 <;> assumption
  exact h2

theorem w586220
    (hinv : w863653.{u}) (n : ℕ) (A : ℕ → w015599.{u})
    (L : w015599.{u})
    (w157548 : ∀ j : ℕ, w883508 (fun d => d ≤ n) j (A j) L)
    (hshift : w516871 (fun d => d ≤ n) A)
    (T : w933046.{u}) (hV : T.v225906) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.w011900 = q)
    (E' : List Y.IdealSheafData)
    (hE : w933046.w189128 (T.w140027 Y q h).boundary E')
    (hV' : ((T.w140027 Y q h).w430183 E').v225906)
    (hP' : ((T.w140027 Y q h).w430183 E').dim ≤ n)
    (w494166 : ∀ x : ↥((T.w140027 Y q h).w430183 E').scheme,
      w900427 ((T.w140027 Y q h).w430183 E').ideal x ≤ (T.mult : ℕ∞)) :
    w543961 h
      (w266125.w871997 hinv A
        ((T.w140027 Y q h).w430183 E')).tow129261
      (w266125.w871997 hinv A T).tow129261 := by
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have w387345 : AlgebraicGeometry.Smooth T.w011900 := by
    cases hV
    assumption
  have w947021 : AlgebraicGeometry.Flat h := inferInstance
  have w575129 : ((T.w140027 Y q h).w430183 E').ideal = T.ideal.comap h :=
    (w947660.w933046.w312385 (T.w140027 Y q h) E').trans
      (w947660.w933046.w798212 T Y q h)
  have w932390 : ((T.w140027 Y q h).w430183 E').mult = T.mult :=
    (w947660.w933046.w754767 (T.w140027 Y q h) E').trans
      (w947660.w933046.w805875 T Y q h)
  have w538962 : ∀ x : ↥((T.w140027 Y q h).w430183 E').scheme,
      w900427 ((T.w140027 Y q h).w430183 E').ideal x
        ≤ ((((T.w140027 Y q h).w430183 E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [w932390]
    exact w494166 x
  have w307406 : w947660.w266125.w469334 hinv (fun d => d ≤ n) A := by
    unfold w947660.w266125.w469334
    intros
    apply w947660.w266125.w130050 hinv
      (fun d => d ≤ n) A
    all_goals assumption
  by_cases hemp : w185976 T.ideal T.mult = ∅
  · have w696604 : w185976 ((T.w140027 Y q h).w430183 E').ideal
        ((T.w140027 Y q h).w430183 E').mult = ∅ := by
      rw [w575129, w932390]
      exact w947660.w266125.w444160 T hV h hemp
    refine w947660.w775370 h _ _ ?_ ?_
    · exact w947660.w266125.w816527 hinv (fun d => d ≤ n) A
        ((T.w140027 Y q h).w430183 E') hV' hP' w538962 w696604
    · exact w947660.w266125.w816527 hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have w713276 : (w185976 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : w947660.w266125.v724991 (fun d => d ≤ n) T := ⟨hP, hO, w713276, hV⟩
    by_cases w696604 : w185976 (T.ideal.comap h) T.mult = ∅
    · have w441808 : w185976 ((T.w140027 Y q h).w430183 E').ideal
          ((T.w140027 Y q h).w430183 E').mult = ∅ := by
        rw [w575129, w932390]
        exact w696604
      have hz : (w266125.w871997 hinv A
          ((T.w140027 Y q h).w430183 E')).length = 0 :=
        w947660.w266125.w816527 hinv (fun d => d ≤ n) A
          ((T.w140027 Y q h).w430183 E') hV' hP' w538962 w441808
      exact w947660.w266125.w130050 hinv
        (fun d => d ≤ n) A T hyp Y h
        (w266125.w871997 hinv A
          ((T.w140027 Y q h).w430183 E')).tow129261 hz w696604
    · have w376054 : (w185976 ((T.w140027 Y q h).w430183 E').ideal
          ((T.w140027 Y q h).w430183 E').mult).Nonempty := by
        rw [w575129, w932390]
        exact Set.nonempty_iff_ne_empty.mpr w696604
      have w221044 : w947660.w266125.v724991 (fun d => d ≤ n)
          ((T.w140027 Y q h).w430183 E') := ⟨hP', w538962, w376054, hV'⟩
      have w913845 : (w947660.w302673.v064459 T).v225906 := w270318.{u} T hV
      have w803744 : (w947660.w266125.w558309 T q h E').v225906 := by
        unfold w947660.w266125.w558309
        exact w882469 (T.w140027 Y q h) E'
          (w947660.w266125.w576231 E') hV' (w126200 E')
      have w455455 : w947660.w266125.v724991 (fun d => d ≤ n)
          (w947660.w266125.w558309 T q h E') :=
        ⟨hP', w538962, w376054, w803744⟩
      have w373709 : w947660.w266125.v724991 (fun d => d ≤ n)
          (w947660.w302673.v064459 T) := hyp.w270318 w270318.{u}
      have w553929 : (w947660.w461099.w679634
          (w947660.w302673.v064459 T) w913845).v225906 :=
        w947660.w180780.w469634 w421288 (fun d => d ≤ n) _ w373709
      have w403388 : (w947660.w461099.w679634
          (w947660.w266125.w558309 T q h E') w803744).v225906 :=
        w947660.w180780.w469634 w421288 (fun d => d ≤ n) _ w455455
      have w929843 : AlgebraicGeometry.IsNoetherian
          (w947660.w461099.w679634
            (w947660.w302673.v064459 T) w913845).scheme := w553929.v980632
      have w683593 : AlgebraicGeometry.IsNoetherian
          (w947660.w461099.w679634
            (w947660.w266125.w558309 T q h E') w803744).scheme :=
        w403388.v980632
      have w523334 : AlgebraicGeometry.IsNoetherian
          (w947660.w461099.w616451
            (w947660.w266125.w558309 T q h E') w803744).v333875 :=
        w403388.v980632
      have w848941 : AlgebraicGeometry.IsLocallyNoetherian
          (w947660.w461099.w616451
            (w947660.w266125.w558309 T q h E') w803744).v333875 :=
        inferInstance
      have w422345 : AlgebraicGeometry.QuasiCompact
          (w947660.w461099.w679634
            (w947660.w302673.v064459 T) w913845).w011900 := by
        constructor
        intro U hU w315701
        have hns : TopologicalSpace.NoetherianSpace
            ↥(w947660.w461099.w679634
              (w947660.w302673.v064459 T) w913845).scheme := inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have w398448 : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.CategoryStruct.comp
            (w947660.w461099.w830995
              (w947660.w266125.w558309 T q h E') w803744) h) := by
        constructor
        intro U hU w315701
        have hns : TopologicalSpace.NoetherianSpace
            ↥(w947660.w461099.w679634
              (w947660.w266125.w558309 T q h E') w803744).scheme :=
          inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have w841135 : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.Limits.pullback.snd
            (CategoryTheory.CategoryStruct.comp
              (w947660.w461099.w830995
                (w947660.w266125.w558309 T q h E') w803744) h)
            (w947660.w461099.w830995 (w947660.w302673.v064459 T) w913845)) :=
        w242368 (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
          w398448
      have w816990 : AlgebraicGeometry.Etale
          (CategoryTheory.Limits.pullback.fst
            (CategoryTheory.CategoryStruct.comp
              (w947660.w461099.w830995
                (w947660.w266125.w558309 T q h E') w803744) h)
            (w947660.w461099.w830995 (w947660.w302673.v064459 T) w913845)) :=
        w101477 (P := @AlgebraicGeometry.Etale.{u}) _ _
          (w947660.w461099.w490376 (w947660.w302673.v064459 T) w913845)
      have w317820 := w947660.w535270
        (CategoryTheory.Limits.pullback.fst
          (CategoryTheory.CategoryStruct.comp
            (w947660.w461099.w830995
              (w947660.w266125.w558309 T q h E') w803744) h)
          (w947660.w461099.w830995 (w947660.w302673.v064459 T) w913845))
        w403388.w658591
      have w058683 : (w947660.w266125.w558309 T q h E').dim
          = (T.w140027 Y q h).dim := rfl
      have w348045 : w947660.w217395
          (CategoryTheory.Limits.pullback
            (CategoryTheory.CategoryStruct.comp
              (w947660.w461099.w830995
                (w947660.w266125.w558309 T q h E') w803744) h)
            (w947660.w461099.w830995 (w947660.w302673.v064459 T) w913845))
          ≤ (T.w140027 Y q h).dim := by
        refine le_trans w317820 ?_
        refine le_trans (w947660.w682550.w604523 _ w803744) ?_
        exact le_of_eq w058683
      exact w947660.w266125.w206063
        hinv (fun d => d ≤ n) (fun _ _ hab hb => le_trans hab hb) A L w157548 hshift
        w421288 w717569 (w502228 w095965.{u})
        w329263.{u} (w924166 hinv (fun d => d ≤ n) A) w307406
        (w631296 hinv n A L w157548) (w877687 hinv (fun d => d ≤ n) A)
        (w033435 (fun d => d ≤ n)) w270318.{u} w076387.{u}
        T hV hP hO q h hq E' hE hV' hP' w913845 w803744
        (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ w841135 w422345)
        w348045

theorem w114828 (hinv : w863653.{u}) (n : ℕ)
    (A : ℕ → w015599.{u}) (L : w015599.{u})
    (w157548 : ∀ j : ℕ, w883508 (fun d => d ≤ n) j (A j) L)
    (hshift : w516871 (fun d => d ≤ n) A) :
    w266125.w846678 hinv (fun d => d ≤ n) A L := by
  have w254445 : w309387.{u} := w421288
  have w891056 : w266125.w309387 hinv (fun d => d ≤ n) A :=
    w631296 hinv n A L w157548
  have w424745 : w266125.w189318 hinv (fun d => d ≤ n) A :=
    w877687 hinv (fun d => d ≤ n) A
  refine ⟨w095965.{u}.w677282, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro k w715245 W' W p g hg hsurj N μ Mem Z w632393
    exact @w947660.w794438 (fun K inst => @w947660.w468520 K inst)
      w587737.{u} k w715245 W W' p g hg hsurj N μ Mem Z w632393
  · intro T hV hP hO K hfK w982931 f E' hE hV' hP' w494166
    exact @w545506 hinv n A L w157548 T hV hP hO K hfK w982931 f E'
      hE hV' hP' w494166
  · intro T hV hP hO K hfK w982931 f E' hE hV' hP' w561346
    exact @w151765 hinv n A L w157548 T hV hP hO K hfK w982931 f
      E' hE hV' hP'
  · intro T h w271599 D i hi
    exact w947660.w266125.w638238 hinv A T h w271599 D i hi
  · intro T h w271599 hd
    exact w947660.w266125.w092771 hinv A w254445 T h w271599 hd
  · intro T h w271599 hd
    have w573381 : T.v225906 := h.valid
    have hcz : CharZero T.base := by
      cases w573381
      assumption
    have w387345 : AlgebraicGeometry.Smooth T.w011900 := by
      cases w573381
      assumption
    have w974165 : AlgebraicGeometry.LocallyOfFiniteType T.w011900 := w573381.w921582
    have hsurj : AlgebraicGeometry.Surjective (w947660.w461099.w830995 T w573381) :=
      w947660.w266125.w543806 w095965.{u} T h
    have w642795 : w947660.w266125.w976215
        (w947660.w461099.w830995 T w573381) :=
      w947660.w682550.w184112 T w573381
    have w098827 : 1 ≤ w947660.w461099.w821039 T := w947660.w653332 T.mult
    have w378092 := w947660.w266125.w092771 hinv A w254445 T h w271599 hd
    exact w947660.w851175 hinv (fun d => d ≤ n) A T h w642795 w098827 w271599 hd w378092.1 w378092.2
      (fun D i hi =>
        w947660.w266125.w638238 hinv A T h w271599 D i hi)
  · intro T hV w271599 I m hm
    exact w964622 T hV w271599 I m hm
  · intro T hV hO s i hi x
    exact w947660.w266125.w446636 w254445 T hV hO s i hi x
  · intro T hV hP hO Y q g w189854 hq E' hE hV' hP' w494166
    exact @w586220 hinv n A L w157548 hshift T hV hP hO Y q g w189854
      hq E' hE hV' hP' w494166
  · intro T hV hP hO Y q g w189854 w217703 hq E' hE hV' hP' w494166
    have hpb := @w586220 hinv n A L w157548 hshift T hV hP hO Y q g
      w189854 hq E' hE hV' hP' w494166
    refine @w947660.w543961.w690804 _ _ _ w217703 _ _ hpb ?_
    intro i hi
    by_cases hemp : w947660.w185976 T.ideal T.mult = ∅
    · exfalso
      have hlen : (w947660.w266125.w871997 hinv A T).tow129261.length = 0 :=
        w947660.w266125.w816527 hinv (fun d => d ≤ n) A T hV hP hO
          hemp
      omega
    · have w713276 : (w947660.w185976 T.ideal T.mult).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hemp
      have hyp : w947660.w266125.v724991 (fun d => d ≤ n) T := ⟨hP, hO, w713276, hV⟩
      obtain ⟨w396367, w223204, heq⟩ :=
        w947660.w266125.w541448 w891056 w424745 w270318.{u}
          w076387.{u} T hyp
      rw [heq] at hi ⊢
      refine w223204.w602709 ?_ i hi
      intro l hl
      exact w891056.w263337 (w947660.w302673.v064459 T)
        (hyp.w270318 w270318.{u}) l hl
  · intro T h
    exact w947660.w266125.w646261 T h
  · intro T h
    exact w947660.w266125.w543806 w095965.{u} T h
  · intro T hV Y q e w429416 hq J w513829 ε hε
    exact @w947660.w266125.w600168 T hV Y q e w429416 hq J w513829 ε hε
  · intro T w573381 hm
    exact w947660.w266125.w817169 T w573381 hm
  · exact w270318.{u}
  · intro T hV w381581 Y q e w429416 _hq hD
    exact @w239724 T hV Y e w429416 hD

theorem w835288 (hinv : w863653.{u}) (n : ℕ)
    (A : ℕ → w015599.{u}) (L L' : w015599.{u})
    (w800715 : w715467 (fun d => d < n) L L')
    (w157548 : ∀ j : ℕ, w883508 (fun d => d ≤ n) j (A j) L)
    (hshift : w516871 (fun d => d ≤ n) A) :
    w398405 (fun d => d ≤ n) (w266125.w871997 hinv A) L :=
  w947660.w266125.w835288 hinv n A L L' w800715 w157548
    (w631296 hinv n A L w157548)
    (w114828 hinv n A L w157548 hshift)

theorem w386583
    (hres : w818840.{u}) :
    ∀ (n : ℕ) (A : ℕ → w015599.{u}) (L L' : w015599.{u}),
      w715467 (fun d => d < n) L L' →
      (∀ j : ℕ, w883508 (fun d => d ≤ n) j (A j) L) →
      w516871 (fun d => d ≤ n) A →
      w398405 (fun d => d ≤ n) ((w605563 hres).w506807 A) L := by
  intro n A L L' w800715 w157548 hshift
  have h : w398405 (fun d => d ≤ n)
      (w266125.w871997 w137122.{u} A) L :=
    w835288 w137122.{u} n A L L' w800715 w157548 hshift
  have heq : (w605563 hres).w506807 A
      = w266125.w871997 w137122.{u} A := by
    funext T
    rfl
  rw [heq]
  exact h

theorem w338130
    (hres : w818840.{u}) :
    ∀ (n : ℕ) (A : ℕ → w015599.{u}) (L L' : w015599.{u}),
      w715467 (fun d => d < n) L L' →
      (∀ j : ℕ, w883508 (fun d => d ≤ n) j (A j) L) →
      w516871 (fun d => d ≤ n) A →
      w398405 (fun d => d ≤ n) ((w605563 hres).w506807 A) L :=
  w386583 hres
