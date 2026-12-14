import Mathlib
import R.M92452
import R.M94334
import R.M98547
import R.M77542
import R.M73430
import R.M04974
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace w947660

abbrev w818857 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : w129261 W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.fst g g) (t.w011900 i)

abbrev w376773 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : w129261 W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.snd g g) (t.w011900 i)

private theorem w882559 {A B C D : Scheme.{u}} {p : A ⟶ B} {q : A ⟶ C}
    {f : B ⟶ D} {h : C ⟶ D} (H : IsPullback p q f h) [AlgebraicGeometry.Flat h] :
    AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) H.flip inferInstance

private theorem w388302 {P P' A B C : Scheme.{u}} {pf : P' ⟶ A} {w603763 : P' ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (H : IsPullback pf w603763 f g) (e : P ≅ P') :
    IsPullback (e.hom ≫ pf) (e.hom ≫ w603763) f g := by
  have E : IsPullback e.hom (e.hom ≫ w603763) w603763 (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have h := E.paste_horiz H
  rwa [Category.id_comp] at h

theorem w368946 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : w129261 W) (n : ℕ) {X : Scheme.{u}} (π : X ⟶ Y)
    (γ : t.v482225 n ⟶ X) [AlgebraicGeometry.Flat γ] [AlgebraicGeometry.QuasiCompact γ]
    (hsq : IsPullback γ (t.w011900 n) π g)
    (e : w818857 g t n ≅ w376773 g t n)
    (w221870 : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.w011900 n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.w011900 n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.w011900 n)
      = pullback.fst (pullback.fst g g) (t.w011900 n))
    (w579784 : e.hom ≫ pullback.snd (pullback.snd g g) (t.w011900 n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.w011900 n) ≫ γ) :
    ((t.center n).map γ).comap γ = t.center n := by
  have w049877 : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.w011900 n))
      (pullback.fst (pullback.fst g g) (t.w011900 n)) (t.w011900 n) (pullback.snd g g) := by
    have h := w388302
      (IsPullback.of_hasPullback (pullback.snd g g) (t.w011900 n)).flip e
    rwa [hbase] at h
  have w524132 := w049877.paste_vert (IsPullback.of_hasPullback g g).flip
  have w500537 : pullback.fst (pullback.fst g g) (t.w011900 n) ≫ pullback.fst g g
      = pullback.snd (pullback.fst g g) (t.w011900 n) ≫ t.w011900 n := pullback.condition
  rw [w500537, ← hsq.w] at w524132
  have comm : (e.hom ≫ pullback.snd (pullback.snd g g) (t.w011900 n)) ≫ γ
      = pullback.snd (pullback.fst g g) (t.w011900 n) ≫ γ := by
    rw [Category.assoc]
    exact w579784
  have key : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.w011900 n))
      (pullback.snd (pullback.fst g g) (t.w011900 n)) γ γ :=
    IsPullback.of_bot w524132 comm hsq
  refine w828643 γ key (t.center n) ?_
  rw [Scheme.IdealSheafData.comap_comp]
  exact w221870

theorem w563776 {W X : Scheme.{u}} {t : w129261 W} {n : ℕ}
    (hn : n < t.length) {γ : t.v482225 n ⟶ X} (w947021 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    ∃ q : t.v482225 (n + 1) ⟶ w686946 ((t.center n).map γ),
      q ≫ w686946.proj ((t.center n).map γ) = t.w058096 n ≫ γ ∧
        IsPullback q (t.w058096 n) (w686946.proj ((t.center n).map γ)) γ := by
  have := w947021
  have h' : w718279 (t.w058096 n) (((t.center n).map γ).comap γ) := by
    rw [hc]
    exact t.w836267 n hn
  exact (w686946.w200027 ((t.center n).map γ)).w580605 γ h'

def w780739 {W X : Scheme.{u}} {t : w129261 W} {n : ℕ}
    (hn : n < t.length) {γ : t.v482225 n ⟶ X} (w947021 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    t.v482225 (n + 1) ⟶ w686946 ((t.center n).map γ) :=
  (w563776 hn w947021 hc).choose

theorem w773578 {W X : Scheme.{u}} {t : w129261 W} {n : ℕ}
    (hn : n < t.length) {γ : t.v482225 n ⟶ X} (w947021 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    w780739 hn w947021 hc ≫ w686946.proj ((t.center n).map γ) = t.w058096 n ≫ γ :=
  (w563776 hn w947021 hc).choose_spec.1

theorem w773087 {W X : Scheme.{u}} {t : w129261 W} {n : ℕ}
    (hn : n < t.length) {γ : t.v482225 n ⟶ X} (w947021 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    IsPullback (w780739 hn w947021 hc) (t.w058096 n)
      (w686946.proj ((t.center n).map γ)) γ :=
  (w563776 hn w947021 hc).choose_spec.2

theorem w007053 {W Y X : Scheme.{u}} (g : W ⟶ Y) (t : w129261 W)
    {n : ℕ} (hn : n < t.length) (π : X ⟶ Y) {γ : t.v482225 n ⟶ X}
    (w947021 : AlgebraicGeometry.Flat γ) (hc : ((t.center n).map γ).comap γ = t.center n)
    (hsq : IsPullback γ (t.w011900 n) π g) :
    IsPullback (w780739 hn w947021 hc) (t.w011900 (n + 1))
      (w686946.proj ((t.center n).map γ) ≫ π) g := by
  have h := (w773087 hn w947021 hc).paste_vert hsq
  rwa [← t.w877406 n] at h

theorem w740405 {W Y X : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : w129261 W) {n : ℕ} (hn : n < t.length) (π : X ⟶ Y)
    {γ : t.v482225 n ⟶ X} (w947021 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n)
    (w550102 : IsPullback γ (t.w011900 n) π g)
    (e : w818857 g t n ≅ w376773 g t n)
    (e' : w818857 g t (n + 1) ≅ w376773 g t (n + 1))
    (hee : e'.hom ≫ t.v890150 (pullback.snd g g) (Nat.le_succ n)
      = t.v890150 (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (w579784 : e.hom ≫ pullback.snd (pullback.snd g g) (t.w011900 n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.w011900 n) ≫ γ) :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.w011900 (n + 1)) ≫ w780739 hn w947021 hc
      = pullback.snd (pullback.fst g g) (t.w011900 (n + 1)) ≫ w780739 hn w947021 hc := by
  have := w947021
  have hfst : AlgebraicGeometry.Flat (pullback.fst g g) :=
    w882559 (IsPullback.of_hasPullback g g)
  have hdc : AlgebraicGeometry.Flat (w780739 hn w947021 hc) :=
    w882559 (w773087 hn w947021 hc)
  have w478360 : pullback.snd (pullback.fst g g) (t.w011900 (n + 1)) ≫ t.w058096 n
      = t.v890150 (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.w011900 n) :=
    (t.v605790 (pullback.fst g g) (Nat.le_succ n)).symm
  have w966706 : pullback.snd (pullback.snd g g) (t.w011900 (n + 1)) ≫ t.w058096 n
      = t.v890150 (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.w011900 n) :=
    (t.v605790 (pullback.snd g g) (Nat.le_succ n)).symm
  have w084668 : pullback.snd (pullback.fst g g) (t.w011900 (n + 1)) ≫ t.w058096 n ≫ γ
      = t.v890150 (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.w011900 n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, w478360]
  have w734624 : pullback.snd (pullback.snd g g) (t.w011900 (n + 1)) ≫ t.w058096 n ≫ γ
      = t.v890150 (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.w011900 n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, w966706]
  have hk : w700544 (((t.center n).map γ).comap
      (pullback.snd (pullback.fst g g) (t.w011900 (n + 1)) ≫
        w780739 hn w947021 hc ≫ w686946.proj ((t.center n).map γ))) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact w700544.w907255
      (w700544.w907255 (w686946.w200027 ((t.center n).map γ)).1
        (w780739 hn w947021 hc)) _
  refine w718279.v849161 (w686946.w200027 ((t.center n).map γ)) hk ?_ ?_
  · simp only [Category.assoc]
    rw [w773578 hn w947021 hc, w734624, w084668, ← Category.assoc, hee,
      Category.assoc, w579784]
  · rw [Category.assoc]

structure w225098 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : w129261 W) (n : ℕ)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.v482225 n ⟶ X)
    (e' : w818857 g t (n + 1) ≅ w376773 g t (n + 1)) where
  total : Scheme.{u}
  w001218 : total ⟶ Y
  down : total ⟶ X
  w421159 : X.IdealSheafData
  w191866 : t.v482225 (n + 1) ⟶ total
  w056331 : w421159.comap γ = t.center n
  w669228 : w718279 down w421159
  w547501 : w191866 ≫ down = t.w058096 n ≫ γ
  w090225 : IsPullback w191866 (t.w058096 n) down γ
  w149790 : IsPullback w191866 (t.w011900 (n + 1)) w001218 g
  w776003 :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.w011900 (n + 1)) ≫ w191866
      = pullback.snd (pullback.fst g g) (t.w011900 (n + 1)) ≫ w191866
  w344033 : w001218 = down ≫ π

def w497665 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : w129261 W) {n : ℕ} (hn : n < t.length)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.v482225 n ⟶ X)
    (hsq : IsPullback γ (t.w011900 n) π g)
    (e : w818857 g t n ≅ w376773 g t n)
    (e' : w818857 g t (n + 1) ≅ w376773 g t (n + 1))
    (hee : e'.hom ≫ t.v890150 (pullback.snd g g) (Nat.le_succ n)
      = t.v890150 (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (w221870 : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.w011900 n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.w011900 n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.w011900 n)
      = pullback.fst (pullback.fst g g) (t.w011900 n))
    (w579784 : e.hom ≫ pullback.snd (pullback.snd g g) (t.w011900 n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.w011900 n) ≫ γ) :
    w225098 g t n π γ e' :=
  haveI hfl : AlgebraicGeometry.Flat γ := w882559 hsq
  haveI w008316 : AlgebraicGeometry.QuasiCompact γ := w836150 hsq.flip
  have hc : ((t.center n).map γ).comap γ = t.center n :=
    w368946 g t n π γ hsq e w221870 hbase w579784
  { total := w686946 ((t.center n).map γ)
    w001218 := w686946.proj ((t.center n).map γ) ≫ π
    down := w686946.proj ((t.center n).map γ)
    w421159 := (t.center n).map γ
    w191866 := w780739 hn hfl hc
    w056331 := hc
    w669228 := w686946.w200027 ((t.center n).map γ)
    w547501 := w773578 hn hfl hc
    w090225 := w773087 hn hfl hc
    w149790 := w007053 g t hn π hfl hc hsq
    w776003 := w740405 g t hn π hfl hc hsq e e' hee w579784
    w344033 := rfl }

end w947660
