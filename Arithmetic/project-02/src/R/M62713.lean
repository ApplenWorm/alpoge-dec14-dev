import Mathlib
import R.M61719
import R.M66304
import R.M29553
import R.M40628
import R.M10459
import R.M91027
import R.M09352
import R.M44920
import R.M17238
import R.M97270
import R.M29989
import R.M96559
import R.M00782
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

private theorem w704820 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ μ' : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : μ = μ')
    (c : w082766 W p N μ Mem Z) : w082766 W p N μ' Mem Z := by
  subst h
  exact c

private theorem w712894 {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : p = p')
    (c : w082766 W p N μ Mem Z) : w082766 W p' N μ Mem Z := by
  subst h
  exact c

private theorem w466827 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : w570236 p I m E) (t : ℕ) :
    w570236.w157866 s t
      = ⋃ D ∈ s.boundary t, (↑D.support : Set ↥(s.v482225 t)) := by
  ext x
  rw [w570236.w776708]
  constructor
  · rintro ⟨D, hD, hx⟩
    exact Set.mem_iUnion₂.2 ⟨D, hD, hx⟩
  · intro hx
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨D, hD, hx⟩

private theorem w738531 {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : w389887 X}
    (hf : AlgebraicGeometry.Flat g)
    (s : w519411 q (I.comap g) m (List.map (fun A => A.comap g) E))
    (D : w462905 g s.w134221.tow129261 d.v751272)
    (w070265 : ∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i))
    (w744165 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (i : ℕ) (hi : i ≤ s.length) :
    s.boundary i = List.map (fun A => A.comap (s.w801590 D i hi)) (d.w512112 E i) := by
  have := hf
  exact w519411.w285297 s D w070265 w744165 i hi

private theorem w545113 {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : w389887 X}
    (hf : AlgebraicGeometry.Flat g) (hs : AlgebraicGeometry.Surjective g)
    (s : w519411 q (I.comap g) m (List.map (fun A => A.comap g) E))
    (D : w462905 g s.w134221.tow129261 d.v751272)
    (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.Surjective (s.w801590 D i hi) := by
  have := hf
  have := hs
  exact w519411.w322370 s D i hi

theorem w360637 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (l : List Y.IdealSheafData) :
    (⋃ J ∈ l.map (fun D => D.comap f), (↑J.support : Set ↥X)) =
      (⇑f) ⁻¹' (⋃ J ∈ l, (↑J.support : Set ↥Y)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨J, w513829, hx⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 w513829
    exact Set.mem_preimage.2 (Set.mem_iUnion₂.2
      ⟨D, hD, (AlgebraicGeometry.Scheme.IdealSheafData.w987728 ..).mp hx⟩)
  · intro hx
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.1 (Set.mem_preimage.1 hx)
    exact Set.mem_iUnion₂.2
      ⟨D.comap f, List.mem_map.2 ⟨D, hD, rfl⟩,
        (AlgebraicGeometry.Scheme.IdealSheafData.w987728 ..).mpr hx⟩

namespace w266125

private theorem w769205 {X : Scheme.{u}} (d : w389887 X)
    (E E' : List X.IdealSheafData) (w004449 : ∀ D ∈ E, D ∈ E') :
    ∀ (t : ℕ) (D : (d.obj t).IdealSheafData), D ∈ d.w512112 E t → D ∈ d.w512112 E' t := by
  intro t
  induction t with
  | zero =>
      intro D hD
      rw [w389887.w388749] at hD ⊢
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hD
      exact List.mem_map.2 ⟨A, w004449 A hA, rfl⟩
  | succ t ih =>
      intro D hD
      rw [w389887.w107889] at hD ⊢
      rcases List.mem_append.1 hD with hmem | hmem
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hmem
        exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨A, ih A hA, rfl⟩))
      · exact List.mem_append.2 (Or.inr hmem)

theorem w285557 (T : w933046.{u}) (d : w389887 T.scheme) (t : ℕ)
    (D : (d.obj t).IdealSheafData)
    (hD : D ∈ d.w512112 (w302673.v064459 T).boundary t) :
    D ∈ d.w512112 T.boundary t := by
  refine w769205 d _ _ ?_ t D hD
  intro A hA
  rw [w302673.w157466] at hA
  exact (List.mem_filter.1 hA).1

section

variable (hinv : w863653.{u}) (P : ℕ → Prop) (A : ℕ → w015599.{u})
  (B : w015599.{u})

theorem w710920 (w254445 : w309387 hinv P A) (hd : w846678 hinv P A B)
    (T : w933046.{u}) (h : v724991 P T) (w313712 : T.mult = 1)
    (d : w389887 T.scheme)
    (w062960 : d.w817765 T.w011900 T.ideal T.mult T.boundary)
    (hpb : w095652 (w461099.w830995 T h.valid)
      (w461099.w381094 T h.valid hinv (w026138 A T)).v751272 d.v751272)
    (t : ℕ) (ht : t < d.length) :
    w082766 ((d.w796055 T.w011900 T.ideal T.mult T.boundary w062960).w134221.v482225 t)
      (w570236.w468724
        (d.w796055 T.w011900 T.ideal T.mult T.boundary w062960).w134221 t)
      ((d.w796055 T.w011900 T.ideal T.mult T.boundary w062960).w134221.ideal t)
      T.mult
      (w570236.w157866
        (d.w796055 T.w011900 T.ideal T.mult T.boundary w062960).w134221 t)
      ((d.w796055 T.w011900 T.ideal T.mult T.boundary w062960).w134221.center t) := by
  classical
  have w947021 := hd.w477501 T h
  have w620745 := hd.w283586 T h
  have w640009 : w461099.w029786 T h.valid = T.ideal :=
    hd.w661414 T h.valid w313712
  have hmul : w461099.w821039 T = T.mult := by
    show w827359 T.mult = T.mult
    rw [w313712]
    exact w609792
  have w166841 : w462905 (w461099.w830995 T h.valid)
      (w461099.w381094 T h.valid hinv (w026138 A T)).w134221.tow129261
      d.v751272 := hpb.w071544
  have hlen : (w461099.w381094 T h.valid hinv (w026138 A T)).length = d.length :=
    w519411.w984669 _ w166841
  have htu : t ≤ (w461099.w381094 T h.valid hinv (w026138 A T)).length := by omega
  have w714513 : t < (w461099.w381094 T h.valid hinv (w026138 A T)).length := by omega
  have hN := hd.w935567 T h d hpb
  have w157548 : ∀ i < d.length, ∃ B',
      w642662 (d.map i) (d.center i) ^ (w461099.w821039 T) * B' =
        (d.w152738 (w461099.w029786 T h.valid) (w461099.w821039 T) i).comap
          (d.map i) := by
    rw [w640009, hmul]
    exact w062960.1
  have w759487 := w519411.w311106
    (w461099.w381094 T h.valid hinv (w026138 A T)) w166841 w157548 t htu
  have w829029 := w519411.w243046
    (w461099.w381094 T h.valid hinv (w026138 A T)) w166841 t w714513
  have w700477 := w738531 w947021
    (w461099.w381094 T h.valid hinv (w026138 A T)) w166841 hN.1 hN.2 t htu
  have w598901 := w232367 (w461099.w830995 T h.valid)
    (w461099.w381094 T h.valid hinv (w026138 A T)).w134221.tow129261 d.v751272
    (w461099.w381094 T h.valid hinv (w026138 A T)).w134221.tow129261.length
    (fun i hi => w166841.comp i hi) w166841.comp_zero (fun i hi => w166841.pullback i hi) t
    (w519411.w323744 _ htu)
  have hw : (w461099.w381094 T h.valid hinv (w026138 A T)).w134221.w011900 t ≫
      w461099.w830995 T h.valid =
      w166841.comp t (w519411.w323744 _ htu) ≫ d.proj t := by
    rw [← w389887.w553969]
    exact w598901.w.symm
  have hw' : (w461099.w381094 T h.valid hinv (w026138 A T)).w134221.w011900 t ≫
      w461099.w830995 T h.valid =
      ((w461099.w381094 T h.valid hinv (w026138 A T)).w801590 w166841 t htu) ≫
        d.proj t := hw
  have hcs := w461099.w020139 T h.valid
  have e1 : (w461099.w381094 T h.valid hinv (w026138 A T)).w134221.w011900 t ≫
      (w461099.w679634 T h.valid).w011900 =
      ((w461099.w381094 T h.valid hinv (w026138 A T)).w801590 w166841 t htu) ≫
        (d.proj t ≫ T.w011900) :=
    (congrArg (fun φ =>
        (w461099.w381094 T h.valid hinv (w026138 A T)).w134221.w011900 t ≫ φ)
        hcs).trans
      (((Category.assoc _ _ _).symm).trans
        ((congrArg (fun φ => φ ≫ T.w011900) hw').trans (Category.assoc _ _ _)))
  have hci : d.w152738 (w461099.w029786 T h.valid)
      (w461099.w679634 T h.valid).mult t = d.w152738 T.ideal T.mult t := by
    rw [w640009, w461099.w435549, hmul]
  have e2 : (w461099.w381094 T h.valid hinv (w026138 A T)).w134221.ideal t =
      (((d.w796055 T.w011900 T.ideal T.mult T.boundary w062960).w134221.ideal t).comap
        ((w461099.w381094 T h.valid hinv (w026138 A T)).w801590 w166841 t htu)) := by
    simp only [w519411.w510445, w389887.w856011]
    exact w759487.trans (congrArg (fun J => J.comap
      ((w461099.w381094 T h.valid hinv (w026138 A T)).w801590 w166841 t htu)) hci)
  have w694113 : (w461099.w381094 T h.valid hinv (w026138 A T)).w134221.center t =
      (((d.w796055 T.w011900 T.ideal T.mult T.boundary w062960).w134221.center t).comap
        ((w461099.w381094 T h.valid hinv (w026138 A T)).w801590 w166841 t htu)) := by
    simp only [w519411.w502449, w389887.w802168]
    exact w829029
  have w033666 : w570236.w157866
      (w461099.w381094 T h.valid hinv (w026138 A T)).w134221 t =
      ((w461099.w381094 T h.valid hinv (w026138 A T)).w801590 w166841 t htu) ⁻¹'
        w570236.w157866
          (d.w796055 T.w011900 T.ideal T.mult T.boundary w062960).w134221 t := by
    simp only [w466827, w519411.w059440,
      w389887.w660008]
    rw [w700477]
    exact w360637 _ _
  have hp : w570236.w468724
      (d.w796055 T.w011900 T.ideal T.mult T.boundary w062960).w134221 t
      = d.proj t ≫ T.w011900 := by
    simp only [w570236.w636240, w519411.w559401,
      w389887.w304725]
    rfl
  refine w712894 hp.symm ?_
  refine hd.w948110 T.base
      ((w461099.w381094 T h.valid hinv (w026138 A T)).obj t) _ _
      ((w461099.w381094 T h.valid hinv (w026138 A T)).w801590 w166841 t htu) ?_ ?_
      _ _ _ _ ?_
  · exact hd.w162215 T h d w166841 t htu
  · exact w545113 w947021 w620745
      (w461099.w381094 T h.valid hinv (w026138 A T)) w166841 t htu
  · have hc : w082766
        ((w461099.w381094 T h.valid hinv (w026138 A T)).w134221.v482225 t)
        ((w461099.w381094 T h.valid hinv (w026138 A T)).w134221.w011900 t ≫
          (w461099.w679634 T h.valid).w011900)
        ((w461099.w381094 T h.valid hinv (w026138 A T)).w134221.ideal t) 1
        (w570236.w157866
          (w461099.w381094 T h.valid hinv (w026138 A T)).w134221 t)
        ((w461099.w381094 T h.valid hinv (w026138 A T)).w134221.center t) :=
      w254445.cert T h w313712 t w714513
    rw [e1, e2, w694113, w033666] at hc
    exact w704820 w313712.symm hc

theorem w010711 (w254445 : w309387 hinv P A) (hd : w846678 hinv P A B)
    (T : w933046.{u}) (w573381 : T.v225906) (hdim : P T.dim)
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (t : ℕ) (ht : t < (w871997 hinv A T).length) :
    w082766 ((w871997 hinv A T).v482225 t)
      (w570236.w468724 (w871997 hinv A T) t)
      ((w871997 hinv A T).ideal t)
      T.mult
      (w570236.w157866 (w871997 hinv A T) t)
      ((w871997 hinv A T).center t) := by
  classical
  rcases Nat.lt_or_ge T.mult 2 with w304552 | w304552
  · have w313712 : T.mult = 1 := le_antisymm (by omega) w573381.one_le_mult
    by_cases hemp : w185976 T.ideal T.mult = ∅
    · have h0 := w816527 hinv P A T w573381 hdim w472461 hemp
      omega
    · have hyp : v724991 P T := ⟨hdim, w472461, Set.nonempty_iff_ne_empty.2 hemp, w573381⟩
      obtain ⟨d, hm', w991977, heq⟩ := w284654 hinv P A B w254445 hd T hyp
      have w534245 : (w302673.v064459 T).mult = 1 := by
        rw [w302673.w208719]; exact w313712
      have w516726 : v724991 P (w302673.v064459 T) := hyp.v064459 hd
      have w724919 := hd.w729752 (w302673.v064459 T) w516726 d w991977
      have w640009 : w461099.w029786 (w302673.v064459 T) w516726.valid =
          (w302673.v064459 T).ideal :=
        hd.w661414 (w302673.v064459 T) w516726.valid w534245
      have hmul : w461099.w821039 (w302673.v064459 T)
          = (w302673.v064459 T).mult := by
        show w827359 (w302673.v064459 T).mult = (w302673.v064459 T).mult
        rw [w534245]
        exact w609792
      rw [w640009, hmul] at w724919
      have w121665 : t < d.length := by
        rw [heq] at ht
        rw [w519411.w610928, w389887.w814837] at ht
        exact ht
      have w632393 := w710920 hinv P A B w254445 hd (w302673.v064459 T) w516726 w534245 d
        w724919 w991977 t w121665
      have hsub : w570236.w157866
          (d.w796055 (w302673.v064459 T).w011900 (w302673.v064459 T).ideal
            (w302673.v064459 T).mult (w302673.v064459 T).boundary w724919).w134221 t ⊆
          w570236.w157866
            (d.w796055 T.w011900 T.ideal T.mult T.boundary hm').w134221 t := by
        simp only [w466827, w519411.w059440,
          w389887.w660008]
        intro x hx
        obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 hx
        exact Set.mem_iUnion₂.2 ⟨D, w285557 T d t D hD, hxD⟩
      have hfin := w411131 hsub w632393
      rw [heq]
      exact w704820 (w302673.w208719 T) hfin
  · exact w082766.w967483 _ _ _ _ _ _ w304552

end

end w266125

end w947660
