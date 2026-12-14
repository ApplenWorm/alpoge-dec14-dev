import Mathlib
import R.M25534
import R.M61719
import R.M66304
import R.M29553
import R.M55916
import R.M40628
import R.M10459
import R.M91027
import R.M17238
import R.M29989
import R.M96559
import R.M00782
import R.M01475
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

theorem w816973 {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.Surjective f] (J : B.IdealSheafData) (μ : ℕ)
    (h : w185976 (J.comap f) μ = ∅) : w185976 J μ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, rfl⟩ := f.surjective x
  have hmem : y ∈ w185976 (J.comap f) μ := by
    rw [w995370]
    exact le_trans ((w995370 J μ (f.base y)).mp hx)
      (w924105 f J y)
  rw [h] at hmem
  simp at hmem

theorem w720650 {A B : Scheme.{u}} (f : A ⟶ B) (J : B.IdealSheafData)
    (h : J.comap f ≠ ⊤) : J ≠ ⊤ := by
  intro w513829
  apply h
  subst w513829
  simp

namespace w266125

theorem v724991.v064459 {P : ℕ → Prop} {T : w933046.{u}} (h : v724991 P T)
    {hinv : w863653.{u}} {A : ℕ → w015599.{u}} {B : w015599.{u}}
    (hd : w846678 hinv P A B) : v724991 P (w302673.v064459 T) := by
  refine ⟨?_, ?_, ?_, hd.w264942 T h.valid⟩
  · have hdim := h.w644766
    rwa [← w302673.w371956 T] at hdim
  · intro x
    exact h.w916535 x
  · exact h.w518603

section

variable (hinv : w863653.{u}) (P : ℕ → Prop) (A : ℕ → w015599.{u})
  (B : w015599.{u})

theorem w332886 (hd : w846678 hinv P A B) (T : w933046.{u}) (h : v724991 P T)
    (d : w389887 T.scheme) :
    (d.w817765 T.w011900 T.ideal T.mult T.boundary ↔
      d.w817765 T.w011900 (w461099.w029786 T h.valid)
        (w461099.w821039 T) T.boundary) ∧
    (d.w817765 T.w011900 T.ideal T.mult T.boundary →
      ∀ i ≤ d.length,
        w185976 (d.w152738 (w461099.w029786 T h.valid)
            (w461099.w821039 T) i) (w461099.w821039 T) =
          w185976 (d.w152738 T.ideal T.mult i) T.mult) := by
  have := h.valid.charZero
  have := h.valid.smooth
  have := h.valid.w921582
  have h2 := hd.w953772
  unfold w256386 at h2
  have key := h2 T.base T.scheme T.w011900 T.ideal T.mult h.valid.one_le_mult
    ⟨(w152092 T.ideal T.mult).mpr h.w916535, h.w518603⟩ T.boundary d
  exact ⟨key.1, key.2.1⟩

theorem w284654 (w254445 : w309387 hinv P A)
    (hd : w846678 hinv P A B) (T : w933046.{u}) (h : v724991 P T) :
    ∃ (d : w389887 T.scheme)
      (hm : d.w817765 T.w011900 T.ideal T.mult T.boundary),
      w095652
          (w461099.w830995 (w302673.v064459 T) (h.v064459 hd).valid)
          (w461099.w381094 (w302673.v064459 T) (h.v064459 hd).valid hinv
            (w026138 A (w302673.v064459 T))).tow389887.v751272
          d.v751272 ∧
        w871997 hinv A T =
          (d.w796055 T.w011900 T.ideal T.mult T.boundary hm).w134221 := by
  obtain ⟨d0, w990778⟩ := w254445.w833226 (w302673.v064459 T) (h.v064459 hd)
  obtain ⟨d, hdesc⟩ :
      ∃ e : w389887 (w302673.v064459 T).scheme,
        w302673.v478784 (w302673.v064459 T)
            (w461099.w679634 (w302673.v064459 T) (h.v064459 hd).valid)
            (w461099.w830995 (w302673.v064459 T) (h.v064459 hd).valid)
            (w461099.w381094 (w302673.v064459 T) (h.v064459 hd).valid hinv
              (w026138 A (w302673.v064459 T))) = some e :=
    w461099.w515469 _ _ ⟨d0, w990778⟩
  have hpb : w095652
      (w461099.w830995 (w302673.v064459 T) (h.v064459 hd).valid)
      (w461099.w381094 (w302673.v064459 T) (h.v064459 hd).valid hinv
        (w026138 A (w302673.v064459 T))).tow389887.v751272 d.v751272 :=
    w461099.w900510 _ _ hdesc
  have hm0 : d.w817765 (w302673.v064459 T).w011900
      (w461099.w029786 (w302673.v064459 T) (h.v064459 hd).valid)
      (w461099.w821039 (w302673.v064459 T))
      (w302673.v064459 T).boundary :=
    hd.w729752 (w302673.v064459 T) (h.v064459 hd) d hpb
  have hm1 : d.w817765 T.w011900 T.ideal T.mult (w302673.v064459 T).boundary :=
    ((w332886 hinv P A B hd (w302673.v064459 T) (h.v064459 hd) d).1).mpr hm0
  have hm : d.w817765 T.w011900 T.ideal T.mult T.boundary :=
    hd.w590095 T h.valid d T.ideal T.mult hm1
  refine ⟨d, hm, hpb, ?_⟩
  exact w461099.w943089 hinv T (w026138 A T) h.valid
    h.w475139 (h.v064459 hd).valid d hdesc hm

theorem w816527 (T : w933046.{u}) (w573381 : T.v225906) (w131722 : P T.dim)
    (w661588 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (hemp : w185976 T.ideal T.mult = ∅) :
    (w871997 hinv A T).length = 0 := by
  have h1 : w302673.v746049 hinv T (w026138 A T) = w302673.w571535 T :=
    w302673.w445366 hinv T (w026138 A T) w573381 hemp
  rw [w232290, h1, w461099.w515385]

theorem w722403 (w254445 : w309387 hinv P A) (hd : w846678 hinv P A B)
    (T : w933046.{u}) (w573381 : T.v225906) (hdim : P T.dim)
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (i : ℕ) (hi : i < (w871997 hinv A T).length) :
    (↑((w871997 hinv A T).center i).support :
      Set ↥((w871997 hinv A T).v482225 i)).Nonempty := by
  by_cases hemp : w185976 T.ideal T.mult = ∅
  · exfalso
    have hb : w871997 hinv A T = w302673.w571535 T :=
      w302673.w445366 hinv T (w026138 A T) w573381 hemp
    rw [hb, w461099.w515385] at hi
    exact Nat.not_lt_zero i hi
  · have h : v724991 P T := ⟨hdim, w472461, Set.nonempty_iff_ne_empty.mpr hemp, w573381⟩
    obtain ⟨d, hm, hpb, heq⟩ := w284654 hinv P A B w254445 hd T h
    have w372828 : ∀ j : ℕ,
        j < (w461099.w381094 (w302673.v064459 T) (h.v064459 hd).valid hinv
              (w026138 A (w302673.v064459 T))).tow389887.v751272.length →
        (w461099.w381094 (w302673.v064459 T) (h.v064459 hd).valid hinv
              (w026138 A (w302673.v064459 T))).tow389887.v751272.center j ≠ ⊤ := by
      intro j hj
      rw [w389887.w390034] at hj
      exact w254445.w263337 (w302673.v064459 T) (h.v064459 hd) j hj
    have w286678 := hpb.w602709 w372828
    rw [heq] at hi ⊢
    rw [w389887.w053695] at hi ⊢
    exact (Scheme.IdealSheafData.w618865 _).mpr (w286678 i hi)

private theorem w269358 {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    (w947021 : AlgebraicGeometry.Flat g) (hsurj : AlgebraicGeometry.Surjective g)
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : w389887 X}
    (t : w519411 q (I.comap g) m (List.map (fun Z => Z.comap g) E))
    (D : w462905 g t.w134221.tow129261 d.v751272)
    (w157548 : ∀ i < d.length, ∃ w808137,
      w642662 (d.map i) (d.center i) ^ m * w808137 = (d.w152738 I m i).comap (d.map i))
    (hres : w185976 (t.ideal t.length) m = ∅) :
    w185976 (d.w152738 I m d.length) m = ∅ := by
  have := w947021
  have := hsurj
  have : AlgebraicGeometry.Surjective (t.w801590 D t.length le_rfl) :=
    w519411.w322370 t D t.length le_rfl
  have w759487 : t.ideal t.length
      = (d.w152738 I m t.length).comap (t.w801590 D t.length le_rfl) :=
    w519411.w311106 t D w157548 t.length le_rfl
  have hlen : t.length = d.length := w519411.w984669 t D
  have h0 : w185976 ((d.w152738 I m t.length).comap (t.w801590 D t.length le_rfl)) m = ∅ := by
    rw [← w759487]
    exact hres
  have h1 := w816973 (t.w801590 D t.length le_rfl)
    (d.w152738 I m t.length) m h0
  rwa [hlen] at h1

theorem w185466 (w254445 : w309387 hinv P A) (hd : w846678 hinv P A B)
    (T : w933046.{u}) (w573381 : T.v225906) (hdim : P T.dim)
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) :
    (w871997 hinv A T).w814892 := by
  rw [w570236.w643998, w570236.w433139]
  by_cases hemp : w185976 T.ideal T.mult = ∅
  · have h1 : w302673.v746049 hinv T (w026138 A T) = w302673.w571535 T :=
      w302673.w445366 hinv T (w026138 A T) w573381 hemp
    rw [w232290, h1, w461099.w515385, w570236.w263128,
      hinv.w193103, hemp, Set.preimage_empty]
  · have h : v724991 P T := ⟨hdim, w472461, Set.nonempty_iff_ne_empty.mpr hemp, w573381⟩
    have h' : v724991 P (w302673.v064459 T) := h.v064459 hd
    obtain ⟨d, hm, hpb, heq⟩ := w284654 hinv P A B w254445 hd T h
    rw [heq]
    simp only [w519411.w510445, w519411.w610928,
      w389887.w856011, w389887.w814837]
    have hm0 : d.w817765 (w302673.v064459 T).w011900
        (w461099.w029786 (w302673.v064459 T) h'.valid)
        (w461099.w821039 (w302673.v064459 T))
        (w302673.v064459 T).boundary :=
      hd.w729752 (w302673.v064459 T) h' d hpb
    have htc := (w332886 hinv P A B hd (w302673.v064459 T) h' d).2
      ((w332886 hinv P A B hd (w302673.v064459 T) h' d).1.mpr hm0) d.length le_rfl
    have D : w462905 (w461099.w830995 (w302673.v064459 T) h'.valid)
        (w461099.w381094 (w302673.v064459 T) h'.valid hinv
          (w026138 A (w302673.v064459 T))).w134221.tow129261 d.v751272 := by
      rw [w519411.w083339]
      exact hpb.w071544
    have key : w185976 (d.w152738
        (w461099.w029786 (w302673.v064459 T) h'.valid)
        (w461099.w821039 (w302673.v064459 T)) d.length)
        (w461099.w821039 (w302673.v064459 T)) = ∅ :=
      w269358 (hd.w477501 (w302673.v064459 T) h')
        (hd.w283586 (w302673.v064459 T) h')
        (I := w461099.w029786 (w302673.v064459 T) h'.valid)
        (m := w461099.w821039 (w302673.v064459 T))
        (E := (w302673.v064459 T).boundary) (d := d)
        (w461099.w381094 (w302673.v064459 T) h'.valid hinv
          (w026138 A (w302673.v064459 T)))
        D hm0.w133838 (w254445.w127779 (w302673.v064459 T) h')
    exact htc.symm.trans key

theorem w022528 (hd : w846678 hinv P A B) (T : w933046.{u}) (w573381 : T.v225906)
    (w131722 : P T.dim) (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (i : ℕ) (hi : i ≤ (w871997 hinv A T).length)
    (x : ↥((w871997 hinv A T).v482225 i)) :
    w900427 ((w871997 hinv A T).ideal i) x ≤ (T.mult : ℕ∞) :=
  hd.order_le T w573381 w472461 (w871997 hinv A T) i hi x

end

end w266125

end w947660
