import Mathlib
import R.M94334
import R.M25534
import R.M47406
import R.M43716
import R.M66304
import R.M97060
import R.M26590
import R.M29553
import R.M55916
import R.M95754
import R.M17658
import R.M99909
import R.M80962
import R.M10459
import R.M91027
import R.M28420
import R.M91976
import R.M11996
import R.M17238
import R.M62783
import R.M29989
import R.M96559
import R.M47130
import R.M89651
import R.M88987
import R.M07460
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M25883
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w180780

def w738144 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary) (n : ℕ) : Prop :=
  ∀ (i : ℕ), i < n → ∀ hi : i < (s.boundary s.length).length,
    w185976 (s.ideal s.length) S.mult ∩
        ((((s.boundary s.length).get ⟨i, hi⟩).support : Set ↥(s.obj s.length))) = ∅

def w464787 (S : w933046.{u}) (H : S.scheme.IdealSheafData)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary) (n : ℕ) : Prop :=
  w738144 S s n ∧ (∀ i < s.length, s.center i ≠ ⊤) ∧
    w059955 (s.proj 0 ≫ S.w011900) [w302673.w664967 s H 0]

theorem w464787.w475757 {S : w933046.{u}} {H : S.scheme.IdealSheafData}
    {s : w519411 S.w011900 S.ideal S.mult S.boundary} {n : ℕ}
    (h : w464787 S H s n) : w738144 S s n := h.1

theorem w464787.w263337 {S : w933046.{u}} {H : S.scheme.IdealSheafData}
    {s : w519411 S.w011900 S.ideal S.mult S.boundary} {n : ℕ}
    (h : w464787 S H s n) : ∀ i < s.length, s.center i ≠ ⊤ := h.2.1

theorem w464787.w553055 {S : w933046.{u}}
    {H : S.scheme.IdealSheafData}
    {s : w519411 S.w011900 S.ideal S.mult S.boundary} {n : ℕ}
    (h : w464787 S H s n) :
    w059955 (s.proj 0 ≫ S.w011900) [w302673.w664967 s H 0] := h.2.2

private theorem w607670 {X : Scheme.{u}} {J : X.IdealSheafData}
    (h : ((J.support : Set ↥X)).Nonempty) : J ≠ ⊤ := by
  intro hc
  obtain ⟨x, hx⟩ := h
  rw [hc] at hx
  have h1 : (1 : ℕ∞) ≤ w900427 (⊤ : X.IdealSheafData) x :=
    (w723165 (⊤ : X.IdealSheafData) x).2 hx
  rw [w915864] at h1
  exact absurd h1 (by simp)

private theorem w153926 {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData)
    (w513829 : J ≠ ⊤) : J.comap e.hom ≠ ⊤ := by
  have hs : ((J.support : Set ↥Y)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hc
    exact w513829 ((AlgebraicGeometry.Scheme.IdealSheafData.w241542 J).2 hc)
  obtain ⟨y, hy⟩ := hs
  have h2 : e.hom (e.inv y) = y := by simp
  have h3 : e.hom.base (e.inv.base y) ∈ J.support := by
    rw [show e.hom.base (e.inv.base y) = y from h2]
    exact hy
  have h4 : e.inv.base y ∈ (J.comap e.hom).support :=
    AlgebraicGeometry.Scheme.IdealSheafData.w987728.2 h3
  exact w607670 ⟨e.inv.base y, h4⟩

private theorem w195590 {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (w513829 : J ≠ ⊤) : J.comap (eqToHom h) ≠ ⊤ :=
  w153926 (eqToIso h) J w513829

private theorem w391877 {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : X.IdealSheafData) (w513829 : J ≠ ⊤) : J.comap e.inv ≠ ⊤ :=
  w153926 e.symm J w513829

private theorem w328433 {X : Scheme.{u}} {I I' D D' : X.IdealSheafData}
    {m : ℕ} (hI : I = I') (hD : D = D')
    (h : w185976 I' m ∩ (D'.support : Set ↥X) = ∅) :
    w185976 I m ∩ (D.support : Set ↥X) = ∅ := by
  subst hI
  subst hD
  exact h

private theorem w975857 {X Y : Scheme.{u}} (hinv : w863653.{u})
    (e : X ≅ Y) (I D : Y.IdealSheafData) (m : ℕ)
    (h : w185976 I m ∩ (D.support : Set ↥Y) = ∅) :
    w185976 (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx1, hx2⟩
  rw [hinv.w193103 e I m] at hx1
  have w430240 : x ∈ (D.comap e.hom).support := hx2
  have w108158 : e.hom.base x ∈ D.support :=
    AlgebraicGeometry.Scheme.IdealSheafData.w987728.1 w430240
  have hmem : e.hom.base x ∈ w185976 I m ∩ (D.support : Set ↥Y) := ⟨hx1, w108158⟩
  rw [h] at hmem
  exact hmem

private theorem w348416 {X Y : Scheme.{u}} (hinv : w863653.{u})
    (h : X = Y) (I D : Y.IdealSheafData) (m : ℕ)
    (hsep : w185976 I m ∩ (D.support : Set ↥Y) = ∅) :
    w185976 (I.comap (eqToHom h)) m ∩ ((D.comap (eqToHom h)).support : Set ↥X) = ∅ :=
  w975857 hinv (eqToIso h) I D m hsep

private theorem w495203 {X Y : Scheme.{u}} (hinv : w863653.{u})
    (e : X ≅ Y) (I D : Y.IdealSheafData) (m : ℕ)
    (h : w185976 (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) = ∅) :
    w185976 I m ∩ (D.support : Set ↥Y) = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hy1, hy2⟩
  have h2 : e.hom (e.inv y) = y := by simp
  have w456038 : e.inv.base y ∈ w185976 (I.comap e.hom) m := by
    rw [hinv.w193103 e I m]
    show e.hom.base (e.inv.base y) ∈ w185976 I m
    rw [show e.hom.base (e.inv.base y) = y from h2]
    exact hy1
  have w475049 : e.inv.base y ∈ ((D.comap e.hom).support : Set ↥X) := by
    have w574872 : e.hom.base (e.inv.base y) ∈ D.support := by
      rw [show e.hom.base (e.inv.base y) = y from h2]
      exact hy2
    exact AlgebraicGeometry.Scheme.IdealSheafData.w987728.2 w574872
  have hmem : e.inv.base y ∈
      w185976 (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) := ⟨w456038, w475049⟩
  rw [h] at hmem
  exact hmem

private theorem w382105 {α : Type*} {L L' : List α} (h : L = L') (n : ℕ)
    (hn : n < L.length) (hn' : n < L'.length) : L[n]'hn = L'[n]'hn' := by
  subst h
  rfl

private theorem w922268 {α β : Type*} (f : α → β) :
    ∀ (L : List α) (n : ℕ) (hn : n < L.length) (hn' : n < (L.map f).length),
      (L.map f)[n]'hn' = f (L[n]'hn) := by
  intro L
  induction L with
  | nil =>
      intro n hn _
      exact absurd hn (Nat.not_lt_zero n)
  | cons a L ih =>
      intro n hn hn'
      cases n with
      | zero => rfl
      | succ r =>
          have h1 : r < L.length := by
            simp only [List.length_cons] at hn
            omega
          have h2 : r < (L.map f).length := by
            simp only [List.length_map, List.length_cons] at hn' ⊢
            omega
          exact ih r h1 h2

private theorem w587578 {α β : Type*} (f : α → β) :
    ∀ (L : List α) (R : List β) (n : ℕ) (hn : n < L.length)
      (hn' : n < (L.map f ++ R).length), (L.map f ++ R)[n]'hn' = f (L[n]'hn) := by
  intro L
  induction L with
  | nil =>
      intro R n hn _
      exact absurd hn (Nat.not_lt_zero n)
  | cons a L ih =>
      intro R n hn hn'
      cases n with
      | zero => rfl
      | succ r =>
          have h1 : r < L.length := by
            simp only [List.length_cons] at hn
            omega
          have h2 : r < (L.map f ++ R).length := by
            simp only [List.length_append, List.length_map, List.length_cons] at hn' ⊢
            omega
          exact ih R r h1 h2

private theorem w849128 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : w519411 p I m E) (i : ℕ) (hi : i ≤ u.length) (n : ℕ) (hn : n < E.length)
    (hn' : n < (u.boundary i).length) :
    (u.boundary i)[n]'hn' = u.v412612 i (E[n]'hn) := by
  have h1 : u.boundary i = E.map (u.v412612 i) ++ u.w512112 ([] : List X.IdealSheafData) i := by
    rw [← w519411.w292729 u i hi]
    exact w389887.w905246 u.tow389887 E i
  have h2 : n < (E.map (u.v412612 i) ++ u.w512112 ([] : List X.IdealSheafData) i).length := by
    rw [← h1]
    exact hn'
  rw [w382105 h1 n hn' h2]
  exact w587578 (u.v412612 i) E
    (u.w512112 ([] : List X.IdealSheafData) i) n hn h2

private theorem w780523 (w254445 : w309387.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w519411 p I m E)
    (t : w519411 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : w863653.{u}) (r : ℕ) (hr : r < (s.v986445 t hinv).length) :
    w185976 ((s.v986445 t hinv).ideal (r + 1)) m ⊆
      ⇑((s.v986445 t hinv).map r) ⁻¹' w185976 ((s.v986445 t hinv).ideal r) m := by
  have hlen := w519411.w811290 s t hinv
  have w588959 : r < (s.w978381 t).length := by
    rw [w519411.w302177]
    omega
  have hb : w718279 ((s.v986445 t hinv).map r) ((s.v986445 t hinv).center r) :=
    (s.v986445 t hinv).w422292 r hr
  have heq : w642662 ((s.v986445 t hinv).map r) ((s.v986445 t hinv).center r) ^ m *
      (s.v986445 t hinv).ideal (r + 1)
        = ((s.v986445 t hinv).ideal r).comap ((s.v986445 t hinv).map r) :=
    w519411.w693427 s t hinv r w588959
  have hsupp : (((s.v986445 t hinv).center r).support : Set ↥((s.v986445 t hinv).obj r)) ⊆
      w185976 ((s.v986445 t hinv).ideal r) m :=
    w519411.w251776 s t hinv r w588959
  exact w254445.w083265 ((s.v986445 t hinv).map r) ((s.v986445 t hinv).center r) hb
    ((s.v986445 t hinv).ideal r) ((s.v986445 t hinv).ideal (r + 1)) m heq hsupp

private theorem w654655 (w254445 : w309387.{u}) (hinv : w863653.{u})
    (S : w933046.{u}) (H : S.scheme.IdealSheafData) (hH : w059955 S.w011900 [H])
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (t : w519411 (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult
      (s.boundary s.length))
    (j : ℕ) (hj : j < S.boundary.length) (hbj : j < (s.boundary s.length).length)
    (w828552 : w464787 S H s j)
    (hN : ∀ i, i ≤ t.length → AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (K : ∀ r : ℕ, (t.obj r).IdealSheafData)
    (h0 : K 0 = ((s.boundary s.length)[j]'hbj).comap t.isoZero.hom)
    (w424931 : ∀ r, r < t.length →
      K (r + 1) = w138317 (t.map r) (t.center r) (K r) ∨
        K (r + 1) = (K r).comap (t.map r))
    (w771277 : ∀ r, r = t.length →
      w185976 (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) = ∅)
    (w951016 : ∀ r, r < t.length → t.center r ≠ ⊤) :
    w464787 S H (s.v986445 t hinv) (j + 1) := by
  have hsub : ∀ r, r ≤ t.length →
      ((t.v412612 r ((s.boundary s.length)[j]'hbj)).support : Set ↥(t.obj r)) ⊆
        ((K r).support : Set ↥(t.obj r)) := by
    intro r hr
    exact w389887.w369904 t.tow389887 hN
      ((s.boundary s.length)[j]'hbj) K h0 w424931 r hr
  have w582318 : ∀ r, r ≤ t.length →
      w185976 (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) = ∅ →
      w185976 (t.ideal r) S.mult ∩
        ((t.v412612 r ((s.boundary s.length)[j]'hbj)).support : Set ↥(t.obj r)) = ∅ := by
    intro r hr hsep
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    have hmem : x ∈ w185976 (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) :=
      ⟨hx1, hsub r hr hx2⟩
    rw [hsep] at hmem
    exact hmem
  have w398276 : (s.v986445 t hinv).length = s.length + t.length :=
    w519411.w811290 s t hinv
  have hsle : s.length ≤ (s.v986445 t hinv).length := by omega
  have hdesc : ∀ r, r < (s.v986445 t hinv).length →
      w185976 ((s.v986445 t hinv).ideal (r + 1)) S.mult ⊆
        ⇑((s.v986445 t hinv).map r) ⁻¹' w185976 ((s.v986445 t hinv).ideal r) S.mult :=
    fun r hr => w780523 w254445 s t hinv r hr
  have w366071 : ∀ r, r ≤ (s.v986445 t hinv).length →
      ((s.v986445 t hinv).boundary r).length = S.boundary.length + r :=
    fun r hr => w519411.v187345 (s.v986445 t hinv) r hr
  have w349619 : (s.w978381 t).obj s.length = s.obj s.length :=
    w519411.w570400 s t (le_refl s.length)
  have w469856 : (s.v986445 t hinv).ideal s.length = (s.ideal s.length).comap (eqToHom w349619) := by
    rw [w519411.w956625 s t hinv s.length,
      w519411.w473342 s t (le_refl s.length)]
  have w712295 : (s.v986445 t hinv).boundary s.length
      = (s.boundary s.length).map (fun D => D.comap (eqToHom w349619)) := by
    rw [w519411.w012705 s t hinv s.length,
      w519411.w383546 s t (le_refl s.length)]
  have w083214 : ∀ (i : ℕ) (hiS : i < (s.boundary s.length).length)
      (hiU : i < ((s.v986445 t hinv).boundary s.length).length),
      w185976 (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[i]'hiS).support : Set ↥(s.obj s.length)) = ∅ →
        w185976 ((s.v986445 t hinv).ideal s.length) S.mult ∩
          ((((s.v986445 t hinv).boundary s.length)[i]'hiU).support :
            Set ↥((s.v986445 t hinv).obj s.length)) = ∅ := by
    intro i hiS hiU hsep
    have w010469 : i < ((s.boundary s.length).map
        (fun D => D.comap (eqToHom w349619))).length := by simpa using hiS
    have w223687 : ((s.v986445 t hinv).boundary s.length)[i]'hiU
        = ((s.boundary s.length)[i]'hiS).comap (eqToHom w349619) :=
      (w382105 w712295 i hiU w010469).trans
        (w922268
          (fun D : (s.obj s.length).IdealSheafData => D.comap (eqToHom w349619))
          (s.boundary s.length) i hiS w010469)
    exact w328433 w469856 w223687
      (w348416 hinv w349619 (s.ideal s.length)
        ((s.boundary s.length)[i]'hiS) S.mult hsep)
  have hmid : ∀ (w328980 : j < ((s.v986445 t hinv).boundary (s.length + t.length)).length),
      w185976 ((s.v986445 t hinv).ideal (s.length + t.length)) S.mult ∩
        ((((s.v986445 t hinv).boundary (s.length + t.length))[j]'w328980).support :
          Set ↥((s.v986445 t hinv).obj (s.length + t.length))) = ∅ := by
    intro w328980
    rcases Nat.eq_zero_or_pos t.length with hz | hpos
    · have hI0 : t.ideal 0 = (s.ideal s.length).comap t.isoZero.hom := t.w263128
      have w593547 : w185976 (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[j]'hbj).support : Set ↥(s.obj s.length)) = ∅ := by
        refine w495203 hinv t.isoZero (s.ideal s.length)
          ((s.boundary s.length)[j]'hbj) S.mult ?_
        have h1 := w582318 0 (Nat.zero_le _) (w771277 0 hz.symm)
        rw [w389887.w173812] at h1
        exact w328433 hI0.symm rfl h1
      have w476634 : j < ((s.v986445 t hinv).boundary s.length).length := by
        have h := w366071 s.length hsle
        omega
      exact (s.v986445 t hinv).w658467 hdesc hj hsle
        (w083214 j hbj w476634 w593547) (s.length + t.length) (Nat.le_add_right _ _)
        (le_of_eq w398276.symm)
    · have w343751 : (s.w978381 t).obj (s.length + t.length) = t.obj t.length :=
        w519411.w359341 s t hpos
      have w440610 : (s.v986445 t hinv).ideal (s.length + t.length)
          = (t.ideal t.length).comap (eqToHom w343751) :=
        w519411.w939334 s t hinv hpos
      have w728985 : (s.v986445 t hinv).boundary (s.length + t.length)
          = (t.boundary t.length).map (fun D => D.comap (eqToHom w343751)) :=
        w519411.w226688 s t hinv hpos
      have w795930 : j < (t.boundary t.length).length := by
        have h := w519411.v187345 t t.length (le_refl t.length)
        omega
      have w702956 : j < ((t.boundary t.length).map
          (fun D => D.comap (eqToHom w343751))).length := by simpa using w795930
      have w230059 : ((s.v986445 t hinv).boundary (s.length + t.length))[j]'w328980
          = ((t.boundary t.length)[j]'w795930).comap (eqToHom w343751) :=
        (w382105 w728985 j w328980 w702956).trans
          (w922268
            (fun D : (t.obj t.length).IdealSheafData => D.comap (eqToHom w343751))
            (t.boundary t.length) j w795930 w702956)
      have w893953 : (t.boundary t.length)[j]'w795930
          = t.v412612 t.length ((s.boundary s.length)[j]'hbj) :=
        w849128 t t.length (le_refl t.length) j hbj w795930
      refine w328433 w440610 w230059 ?_
      refine w348416 hinv w343751 (t.ideal t.length)
        ((t.boundary t.length)[j]'w795930) S.mult ?_
      exact w328433 rfl w893953
        (w582318 t.length (le_refl t.length) (w771277 t.length rfl))
  have htop : ∀ (w328980 : j < ((s.v986445 t hinv).boundary ((s.v986445 t hinv).length)).length),
      w185976 ((s.v986445 t hinv).ideal ((s.v986445 t hinv).length)) S.mult ∩
        ((((s.v986445 t hinv).boundary ((s.v986445 t hinv).length))[j]'w328980).support :
          Set ↥((s.v986445 t hinv).obj ((s.v986445 t hinv).length))) = ∅ := by
    intro w328980
    have w382271 : j < ((s.v986445 t hinv).boundary (s.length + t.length)).length := by
      have h := w366071 (s.length + t.length) (le_of_eq w398276.symm)
      omega
    exact (s.v986445 t hinv).w658467 hdesc hj (le_of_eq w398276.symm)
      (hmid w382271) ((s.v986445 t hinv).length) (le_of_eq w398276.symm) (le_refl _)
  refine ⟨?_, ?_, w501701 S (s.v986445 t hinv) H hH⟩
  · intro i hi hii
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i j with hij | hij
    · have w640915 : i < S.boundary.length := lt_trans hij hj
      have w634383 : i < ((s.v986445 t hinv).boundary s.length).length := by
        have h := w366071 s.length hsle
        omega
      have hiS : i < (s.boundary s.length).length := by
        have h := w519411.v187345 s s.length (le_refl s.length)
        omega
      have hbase : w185976 (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[i]'hiS).support : Set ↥(s.obj s.length)) = ∅ := by
        have h := w828552.1 i hij hiS
        simp only [List.get_eq_getElem] at h
        exact h
      exact (s.v986445 t hinv).w658467 hdesc w640915 hsle
        (w083214 i hiS w634383 hbase) ((s.v986445 t hinv).length) hsle (le_refl _)
    · have w066243 : i = j := by omega
      subst w066243
      exact htop hii
  · intro r hr
    rw [w519411.w186791]
    rcases lt_trichotomy r s.length with h | h | h
    · rw [w519411.w290759 s t h]
      exact w195590 _ _ (w828552.2.1 r h)
    · subst h
      rw [w519411.w800260 s t]
      have hpos : 0 < t.length := by omega
      exact w195590 _ _
        (w391877 t.isoZero (t.center 0) (w951016 0 hpos))
    · rw [w519411.w375188 s t h]
      have hlt : r - s.length < t.length := by omega
      exact w195590 _ _ (w951016 (r - s.length) hlt)

theorem w768468 (w254445 : w309387.{u}) (hinv : w863653.{u})
    (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → w015599.{u})
    (B : w015599.{u}) (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (w790002 : P T.dim) (S : w933046.{u}) (hV : S.v225906)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞)) (w544281 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData) (hH : w059955 S.w011900 [H])
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (j : ℕ) (hj : j < S.boundary.length) (w828552 : w464787 S H s j) :
    w464787 S H
      (w302673.w562648 hinv T (w266125.w026138 A T) S s [] 0 j) (j + 1) := by
  classical
  have hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900) :=
    w961802 w254445 S hV s s.length (le_refl s.length)
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hbj : j < (s.boundary s.length).length := by
    have h := w519411.v187345 s s.length (le_refl s.length)
    omega
  have w177259 : w059955 (s.proj s.length ≫ S.w011900) (s.boundary s.length) := by
    have h := (w254445.w295505 S hV s.w134221 s.length (le_refl s.length)).w240350
    simp at h
    with_unfolding_all exact h
  have w745809 : w059955 (s.proj s.length ≫ S.w011900)
      (([] : List ((s.obj s.length)).IdealSheafData) ++ (s.boundary s.length).drop 0) := by
    simpa using w177259
  have hVc : (w461099.w187242 S s hft [] 0).v225906 :=
    w048870 w254445 S hV s hft [] 0 w745809
  have w883709 : (w461099.w187242 S s hft [] 0).dim ≤ T.dim := by
    have h1 := w254445.w653031 S hV s.w134221 s.length (le_refl s.length)
    have h2 : (w461099.w187242 S s hft [] 0).dim ≤ S.dim := by
      with_unfolding_all exact h1
    exact le_trans h2 w544281
  have w528673 : P (w461099.w187242 S s hft [] 0).dim := hmono _ _ w883709 w790002
  have w699183 := w134973.w206861 w254445 S hV hm hO s hft [] 0 hVc
  have w134881 := w134973.w654306 w254445 S hV hm hO s hft [] 0 hVc
  have w255254 : (w461099.w187242 S s hft [] 0).boundary = s.boundary s.length := by
    rw [w461099.w007961]
    simp
  have w780934 : j < (w461099.w187242 S s hft [] 0).boundary.length := by
    rw [w255254]
    exact hbj
  have w346052 : j < (([] : List ((s.obj s.length)).IdealSheafData)
      ++ (s.boundary s.length).drop 0).length := by simpa using hbj
  have w183786 : ∀ D ∈ (s.boundary s.length).take 0,
      w185976 (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
    intro D hD
    simp at hD
  obtain ⟨w062960, w215363, hcos⟩ := w134973.w063499 w254445 hinv T P A B j (hspec j)
    (w266125.w026138 A T) (fun _ _ _ => rfl) S hV hm hO s [] 0 hft w883709 w528673 hVc
    w346052 w183786
  obtain ⟨w385141, bv, _, w221389, _, w726338, w522864, w312752, _⟩ :=
    (hspec j).shape (w461099.w187242 S s hft [] 0) hVc w528673 w699183 w134881 w780934
  have w515234 : ((w461099.w187242 S s hft [] 0).boundary.get ⟨j, w780934⟩)
      = (s.boundary s.length)[j]'hbj := by
    simp only [List.get_eq_getElem]
    exact w382105 w255254 j w780934 hbj
  rw [w215363]
  refine w654655 w254445 hinv S H hH s _ j hj hbj w828552 ?_ w385141 ?_ ?_ ?_ ?_
  · intro i hi
    exact w569533 w254445 S hV s hft [] 0 hVc
      (A j (w461099.w187242 S s hft [] 0)) i hi
  · rw [w221389, w515234]
    with_unfolding_all rfl
  · intro r hr
    by_cases hb : bv = true ∧ r = 0
    · obtain ⟨hb1, hb2⟩ := hb
      subst hb2
      exact Or.inr (w726338 hb1).2.2
    · exact Or.inl (w522864 r hr hb)
  · intro r w227885
    have hrr' : r = (A j (w461099.w187242 S s hft [] 0)).length := w227885
    subst hrr'
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    have hc := hcos ((A j (w461099.w187242 S s hft [] 0)).length) (le_refl _)
    have w132172 : x ∈ w185976
        ((w389887.w572565 (A j (w461099.w187242 S s hft [] 0)).tow129261).w152738
          (s.ideal s.length) S.mult ((A j (w461099.w187242 S s hft [] 0)).length))
        S.mult := hx1
    rw [hc] at w132172
    have hmem : x ∈ w185976
        (w570236.w160347 (A j (w461099.w187242 S s hft [] 0)))
        (w461099.w187242 S s hft [] 0).mult ∩
        (((w385141 ((A j (w461099.w187242 S s hft [] 0)).length)).support) :
          Set ↥((A j (w461099.w187242 S s hft [] 0)).v482225
            ((A j (w461099.w187242 S s hft [] 0)).length))) := ⟨w132172, hx2⟩
    rw [w312752] at hmem
    exact hmem
  · intro r hr htop
    exact ((hspec j).center_nonempty (w461099.w187242 S s hft [] 0) hVc w528673 w699183 w134881
      w780934 r hr).ne_empty
      ((AlgebraicGeometry.Scheme.IdealSheafData.w241542 _).1 htop)

abbrev w903342 (T : w933046.{u}) (w573381 : T.v225906) (hinv : w863653.{u})
    (A : ℕ → w015599.{u}) (j : ℕ) :
    w519411 (w461099.w679634 T w573381).w011900
      (w461099.w679634 T w573381).ideal (w461099.w679634 T w573381).mult
      (w461099.w679634 T w573381).boundary :=
  w302673.w080757 hinv T (w266125.w026138 A T)
    (w461099.w679634 T w573381) j

abbrev w329585 (T : w933046.{u}) (w573381 : T.v225906) (hinv : w863653.{u})
    (A : ℕ → w015599.{u}) :
    w519411 (w461099.w679634 T w573381).w011900
      (w461099.w679634 T w573381).ideal (w461099.w679634 T w573381).mult
      (w461099.w679634 T w573381).boundary :=
  w903342 T w573381 hinv A (w461099.w679634 T w573381).boundary.length

abbrev w908688 (T : w933046.{u}) (w573381 : T.v225906) (hinv : w863653.{u})
    (A : ℕ → w015599.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((w329585 T w573381 hinv A).proj (w329585 T w573381 hinv A).length ≫
        (w461099.w679634 T w573381).w011900)) : w933046.{u} :=
  w461099.w187242 (w461099.w679634 T w573381) (w329585 T w573381 hinv A) hft
    [w302673.w850510 (w329585 T w573381 hinv A) (w461099.w347473 T w573381)]
    (w461099.w679634 T w573381).boundary.length

theorem w303491 (w254445 : w309387.{u}) (hinv : w863653.{u})
    (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → w015599.{u})
    (B : w015599.{u}) (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (h : w266125.v724991 P T)
    (j : ℕ) (hj : j ≤ (w461099.w679634 T h.valid).boundary.length) :
    w464787 (w461099.w679634 T h.valid)
      (w461099.w347473 T h.valid) (w903342 T h.valid hinv A j) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      have h0 : w903342 T h.valid hinv A 0
          = w819959 (w461099.w679634 T h.valid).w011900
              (w461099.w679634 T h.valid).ideal
              (w461099.w679634 T h.valid).mult
              (w461099.w679634 T h.valid).boundary :=
        w461099.w065790 hinv T (w266125.w026138 A T)
          (w461099.w679634 T h.valid)
      refine And.intro ?_ (And.intro ?_ ?_)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · rw [h0]
        intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · exact w501701 (w461099.w679634 T h.valid)
          (w903342 T h.valid hinv A 0) (w461099.w347473 T h.valid)
          (w344590 w254445 P T h)
  | succ n ih =>
      intro hj
      have hn : n < (w461099.w679634 T h.valid).boundary.length := hj
      have w828552 := ih (Nat.le_of_succ_le hj)
      have hsucc : w903342 T h.valid hinv A (n + 1)
          = w302673.w562648 hinv T (w266125.w026138 A T)
              (w461099.w679634 T h.valid) (w903342 T h.valid hinv A n) [] 0 n :=
        w461099.w526323 hinv T (w266125.w026138 A T)
          (w461099.w679634 T h.valid) n
      rw [hsucc]
      exact w768468 w254445 hinv P hmono A B hspec T h.w644766
        (w461099.w679634 T h.valid) (w469634 w254445 P T h)
        (w438046 w254445 P T h) (w254445.w604523 T h.valid)
        (w461099.w347473 T h.valid) (w344590 w254445 P T h)
        (w903342 T h.valid hinv A n) n hn w828552

private theorem w244906 {α : Type*} (Q : α → Prop) :
    ∀ (L : List α) (n : ℕ),
      (∀ i : ℕ, i < n → ∀ hi : i < L.length, Q (L.get ⟨i, hi⟩)) → ∀ a ∈ L.take n, Q a := by
  intro L
  induction L with
  | nil =>
      intro n _ a ha
      simp at ha
  | cons b L ih =>
      intro n hQ a ha
      cases n with
      | zero => simp at ha
      | succ m =>
          have ha' : a ∈ b :: L.take m := ha
          rcases List.mem_cons.mp ha' with rfl | ha''
          · exact hQ 0 (Nat.succ_pos m) (by simp)
          · exact ih m
              (fun i w588651 hi => hQ (i + 1) (Nat.succ_lt_succ w588651) (Nat.succ_lt_succ hi)) a ha''

theorem w472380 (w254445 : w309387.{u}) (hinv : w863653.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → w015599.{u})
    (B : w015599.{u}) (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (h : w266125.v724991 P T) :
    ∃ hft : AlgebraicGeometry.LocallyOfFiniteType
        ((w329585 T h.valid hinv A).proj (w329585 T h.valid hinv A).length ≫
          (w461099.w679634 T h.valid).w011900),
      ∃ _hV : (w908688 T h.valid hinv A hft).v225906,
        P (w908688 T h.valid hinv A hft).dim ∧
        ∃ w062960 : (w389887.w572565
            (A 0 (w908688 T h.valid hinv A hft)).tow129261).w817765
            ((w329585 T h.valid hinv A).proj (w329585 T h.valid hinv A).length ≫
              (w461099.w679634 T h.valid).w011900)
            ((w329585 T h.valid hinv A).ideal (w329585 T h.valid hinv A).length)
            (w461099.w679634 T h.valid).mult
            ((w329585 T h.valid hinv A).boundary
              (w329585 T h.valid hinv A).length),
          w461099.w381094 T h.valid hinv (w266125.w026138 A T) =
              (w329585 T h.valid hinv A).v986445
                (w281069 (w461099.w679634 T h.valid)
                  (w329585 T h.valid hinv A)
                  hft
                  [w302673.w850510 (w329585 T h.valid hinv A)
                    (w461099.w347473 T h.valid)]
                  (w461099.w679634 T h.valid).boundary.length
                  (A 0 (w908688 T h.valid hinv A hft)) w062960) hinv ∧
            ∀ i ≤ (A 0 (w908688 T h.valid hinv A hft)).tow129261.length,
              w185976
                  ((w389887.w572565
                      (A 0 (w908688 T h.valid hinv A hft)).tow129261).w152738
                    ((w329585 T h.valid hinv A).ideal
                      (w329585 T h.valid hinv A).length)
                    (w461099.w679634 T h.valid).mult i)
                  (w461099.w679634 T h.valid).mult =
                w185976 ((A 0 (w908688 T h.valid hinv A hft)).ideal i)
                  (w827359 (w461099.w679634 T h.valid).mult) := by
  have hV : (w461099.w679634 T h.valid).v225906 := w469634 w254445 P T h
  have hO : ∀ x : ↥(w461099.w679634 T h.valid).scheme,
      w900427 (w461099.w679634 T h.valid).ideal x ≤
        ((w461099.w679634 T h.valid).mult : ℕ∞) :=
    w438046 w254445 P T h
  have hft : AlgebraicGeometry.LocallyOfFiniteType
      ((w329585 T h.valid hinv A).proj (w329585 T h.valid hinv A).length ≫
        (w461099.w679634 T h.valid).w011900) :=
    w961802 w254445 (w461099.w679634 T h.valid) hV
      (w329585 T h.valid hinv A) (w329585 T h.valid hinv A).length (le_refl _)
  have hadm := w759994 w254445 P T h
  have w579418 := w501701 (w461099.w679634 T h.valid)
    (w329585 T h.valid hinv A) (w461099.w347473 T h.valid)
    (w344590 w254445 P T h)
  have w937731 := w347917 w254445 (w461099.w679634 T h.valid)
    hV hO (w461099.w347473 T h.valid) hadm (w329585 T h.valid hinv A) w579418
    (w329585 T h.valid hinv A).length (le_refl _)
  have w014034 : w059955
      ((w329585 T h.valid hinv A).proj (w329585 T h.valid hinv A).length ≫
        (w461099.w679634 T h.valid).w011900)
      ([w302673.w850510 (w329585 T h.valid hinv A)
          (w461099.w347473 T h.valid)] ++
        ((w329585 T h.valid hinv A).boundary
          (w329585 T h.valid hinv A).length).drop
            (w461099.w679634 T h.valid).boundary.length) := by
    exact w937731
  have hVc : (w908688 T h.valid hinv A hft).v225906 :=
    w048870 w254445 (w461099.w679634 T h.valid) hV
      (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length w014034
  have hdim : (w908688 T h.valid hinv A hft).dim ≤ T.dim := by
    have h1 := w254445.w653031 (w461099.w679634 T h.valid) hV
      (w329585 T h.valid hinv A).w134221 (w329585 T h.valid hinv A).length
      (le_refl _)
    have h2 := w254445.w604523 T h.valid
    have h3 : (w908688 T h.valid hinv A hft).dim ≤
        (w461099.w679634 T h.valid).dim := by
      with_unfolding_all exact h1
    exact le_trans h3 h2
  have hP : P (w908688 T h.valid hinv A hft).dim := hmono _ _ hdim h.w644766
  have hj : 0 < ([w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)] ++
      ((w329585 T h.valid hinv A).boundary
        (w329585 T h.valid hinv A).length).drop
          (w461099.w679634 T h.valid).boundary.length).length := by
    rw [List.singleton_append, List.length_cons]
    omega
  have w828552 := w303491 w254445 hinv P hmono A B hspec T h
    (w461099.w679634 T h.valid).boundary.length (le_refl _)
  have htop : w738144 (w461099.w679634 T h.valid) (w329585 T h.valid hinv A)
      (w461099.w679634 T h.valid).boundary.length := And.left w828552
  have hsep : ∀ D ∈ ((w329585 T h.valid hinv A).boundary
        (w329585 T h.valid hinv A).length).take
          (w461099.w679634 T h.valid).boundary.length,
      w185976 ((w329585 T h.valid hinv A).ideal
            (w329585 T h.valid hinv A).length)
          (w461099.w679634 T h.valid).mult ∩
        ((D.support : Set ↥((w329585 T h.valid hinv A).obj
          (w329585 T h.valid hinv A).length))) = ∅ :=
    w244906 _ _ _ htop
  obtain ⟨w062960, heq, hcos⟩ := w134973.w063499 w254445 hinv T P A B 0 (hspec 0)
    (w266125.w026138 A T) (fun _ _ _ => rfl)
    (w461099.w679634 T h.valid) hV hV.one_le_mult hO
    (w329585 T h.valid hinv A)
    [w302673.w850510 (w329585 T h.valid hinv A)
      (w461099.w347473 T h.valid)]
    (w461099.w679634 T h.valid).boundary.length hft hdim hP hVc hj hsep
  have hcover : w461099.w381094 T h.valid hinv (w266125.w026138 A T) =
      w302673.w562648 hinv T (w266125.w026138 A T)
        (w461099.w679634 T h.valid) (w329585 T h.valid hinv A)
        [w302673.w850510 (w329585 T h.valid hinv A)
          (w461099.w347473 T h.valid)]
        (w461099.w679634 T h.valid).boundary.length 0 :=
    w461099.w227931 hinv T (w266125.w026138 A T)
      (w461099.w679634 T h.valid) (w461099.w347473 T h.valid)
  refine ⟨hft, hVc, hP, w062960, ?_, hcos⟩
  rw [hcover]
  exact heq

end w180780

end w947660

end
