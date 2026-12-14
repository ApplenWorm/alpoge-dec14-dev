import Mathlib
import R.M61719
import R.M98547
import R.M17658
import R.M91027
import R.M49707
import R.M10244
import R.M16430
import R.M88987
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w648944

variable {X X' : Scheme.{u}}

def w473737 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | (n + 1) => f n + 1

@[simp] theorem w598809 (f : ℕ → ℕ) : w473737 f 0 = 0 := rfl

@[simp] theorem w130638 (f : ℕ → ℕ) (n : ℕ) : w473737 f (n + 1) = f n + 1 := rfl

def w954896 (f : ℕ → ℕ) : ℕ → ℕ := fun j => f j + 1

@[simp] theorem w084806 (f : ℕ → ℕ) (j : ℕ) : w954896 f j = f j + 1 := rfl

private theorem w439135 (Z : X.IdealSheafData) (w512847 : w718279 (𝟙 X) Z)
    (d : w389887 X) : (w389887.w705578 Z w512847 d).v751272.v482225 0 = X :=
  (w389887.w482395 (w389887.w705578 Z w512847 d) 0).trans
    (w389887.w406811 Z w512847 d)

private theorem w521613 (Z : X.IdealSheafData) (w512847 : w718279 (𝟙 X) Z)
    (d : w389887 X) (n : ℕ) :
    (w389887.w705578 Z w512847 d).v751272.v482225 (n + 1) = d.v751272.v482225 n :=
  (w389887.w482395 (w389887.w705578 Z w512847 d) (n + 1)).trans
    ((w389887.w107255 Z w512847 d n).trans (w389887.w482395 d n).symm)

private theorem w345325 (Z : X.IdealSheafData) (w512847 : w718279 (𝟙 X) Z)
    (d : w389887 X) :
    (w389887.w705578 Z w512847 d).v751272.length = d.v751272.length + 1 := by
  rw [w389887.w390034, w389887.w357920, w389887.w390034]

private theorem w659002 (Z : X.IdealSheafData) (w512847 : w718279 (𝟙 X) Z)
    (d : w389887 X) (n : ℕ)
    (h : n + 1 ≤ (w389887.w705578 Z w512847 d).v751272.length) : n ≤ d.v751272.length := by
  rw [w345325] at h
  omega

private def w589992 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ)) :
    ∀ j : ℕ, j ≤ (w389887.w705578 (Z.comap φ) hZ' d').v751272.length →
      ((w389887.w705578 (Z.comap φ) hZ' d').v751272.v482225 j ⟶
        (w389887.w705578 Z w512847 d).v751272.v482225 (w473737 c.idx j))
  | 0, _ =>
      eqToHom (w439135 (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (w439135 Z w512847 d).symm
  | (n + 1), h =>
      eqToHom (w521613 (Z.comap φ) hZ' d' n) ≫
        c.map n (w659002 (Z.comap φ) hZ' d' n h) ≫
        eqToHom (w521613 Z w512847 d (c.idx n)).symm

private theorem w458897 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ)) :
    w473737 c.idx (w389887.w705578 (Z.comap φ) hZ' d').v751272.length =
      (w389887.w705578 Z w512847 d).v751272.length := by
  rw [w345325, w345325, w130638, c.w042116]

private theorem w657556 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (w389887.w705578 (Z.comap φ) hZ' d').v751272.length) :
    w473737 c.idx j < (w389887.w705578 Z w512847 d).v751272.length := by
  have hlen' := w345325 (Z.comap φ) hZ' d'
  have hlen := w345325 Z w512847 d
  rw [hlen'] at hj
  rw [hlen]
  cases j with
  | zero =>
      simp only [w598809]
      omega
  | succ n =>
      have hn : n < d'.v751272.length := by omega
      have hc := c.w385908 n hn
      simp only [w130638]
      omega

private theorem w383760 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w880133 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (w389887.w705578 (Z.comap φ) hZ' d').v751272.length) :
    w473737 c.idx j < w473737 c.idx (j + 1) := by
  cases j with
  | zero =>
      simp only [w598809, w130638]
      omega
  | succ n =>
      have hn : n < d'.v751272.length := by
        rw [w345325] at hj
        omega
      have w424931 : c.idx n < c.idx (n + 1) := c.w521986 n hn
      simp only [w130638]
      omega

private theorem w556003 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (w512847 : w718279 (𝟙 Y) Z) (d : w389887 Y) (n : ℕ) :
    (w389887.w705578 Z w512847 d).proj (n + 1) = d.proj n := by
  induction n with
  | zero =>
      rw [w389887.w375097 (w389887.w705578 Z w512847 d) 0,
        w389887.w991095 Z w512847 d,
        w389887.v161519 (w389887.w705578 Z w512847 d)]
      exact (Category.comp_id _).trans (w389887.v161519 d).symm
  | succ m ih =>
      rw [w389887.w375097 (w389887.w705578 Z w512847 d) (m + 1),
        w389887.w492542 Z w512847 d m, ih]
      exact (w389887.w375097 d m).symm

private theorem w262604 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (w512847 : w718279 (𝟙 Y) Z) (d : w389887 Y) :
    (w389887.w705578 Z w512847 d).v751272.w011900 0 = 𝟙 Y :=
  (w389887.w553969 (w389887.w705578 Z w512847 d) 0).trans
    ((w389887.v161519 (w389887.w705578 Z w512847 d)).trans rfl)

private theorem w701024 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (w512847 : w718279 (𝟙 Y) Z) (d : w389887 Y) (n : ℕ) :
    (w389887.w705578 Z w512847 d).v751272.w011900 (n + 1) = d.v751272.w011900 n :=
  (w389887.w553969 (w389887.w705578 Z w512847 d) (n + 1)).trans
    ((w556003 Z w512847 d n).trans (w389887.w553969 d n).symm)

private theorem w735819 {A B : Scheme.{u}} (f : A ⟶ B) (h1 : A = A)
    (h2 : B = B) : eqToHom h1 ≫ f ≫ eqToHom h2 = f := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem w372547 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (w389887.w705578 (Z.comap φ) hZ' d').v751272.length) :
    w589992 c Z w512847 hZ' 0 hj = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem w867198 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ)) (n : ℕ)
    (h : n + 1 ≤ (w389887.w705578 (Z.comap φ) hZ' d').v751272.length)
    (hn : n ≤ d'.v751272.length) :
    w589992 c Z w512847 hZ' (n + 1) h = c.map n hn := by
  show eqToHom (w521613 (Z.comap φ) hZ' d' n) ≫
      c.map n (w659002 (Z.comap φ) hZ' d' n h) ≫
      eqToHom (w521613 Z w512847 d (c.idx n)).symm = c.map n hn
  exact w735819 (c.map n hn) (w521613 (Z.comap φ) hZ' d' n)
    (w521613 Z w512847 d (c.idx n)).symm

private theorem w519579 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (w389887.w705578 (Z.comap φ) hZ' d').v751272.length) :
    IsPullback (w589992 c Z w512847 hZ' 0 hj)
      ((w389887.w705578 (Z.comap φ) hZ' d').v751272.w011900 0)
      ((w389887.w705578 Z w512847 d).v751272.w011900 (w473737 c.idx 0)) φ := by
  have key : IsPullback φ (𝟙 X') (𝟙 X) φ := (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  have h1 : w589992 c Z w512847 hZ' 0 hj = φ := w372547 c Z w512847 hZ' hj
  have h2 : (w389887.w705578 (Z.comap φ) hZ' d').v751272.w011900 0 = 𝟙 X' :=
    w262604 (Z.comap φ) hZ' d'
  have h3 : (w389887.w705578 Z w512847 d).v751272.w011900 (w473737 c.idx 0) = 𝟙 X :=
    w262604 Z w512847 d
  rw [h1, h2, h3]
  exact key

private theorem w486477 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ)) (n : ℕ)
    (hj : n + 1 ≤ (w389887.w705578 (Z.comap φ) hZ' d').v751272.length) :
    IsPullback (w589992 c Z w512847 hZ' (n + 1) hj)
      ((w389887.w705578 (Z.comap φ) hZ' d').v751272.w011900 (n + 1))
      ((w389887.w705578 Z w512847 d).v751272.w011900 (w473737 c.idx (n + 1))) φ := by
  have h1 : w589992 c Z w512847 hZ' (n + 1) hj =
      c.map n (w659002 (Z.comap φ) hZ' d' n hj) :=
    w867198 c Z w512847 hZ' n hj (w659002 (Z.comap φ) hZ' d' n hj)
  have h2 : (w389887.w705578 (Z.comap φ) hZ' d').v751272.w011900 (n + 1) =
      d'.v751272.w011900 n := w701024 (Z.comap φ) hZ' d' n
  have h3 : (w389887.w705578 Z w512847 d).v751272.w011900 (w473737 c.idx (n + 1)) =
      d.v751272.w011900 (c.idx n) := w701024 Z w512847 d (c.idx n)
  rw [h1, h2, h3]
  exact c.isPullback n (w659002 (Z.comap φ) hZ' d' n hj)

private theorem w732207 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j ≤ (w389887.w705578 (Z.comap φ) hZ' d').v751272.length) :
    IsPullback (w589992 c Z w512847 hZ' j hj)
      ((w389887.w705578 (Z.comap φ) hZ' d').v751272.w011900 j)
      ((w389887.w705578 Z w512847 d).v751272.w011900 (w473737 c.idx j)) φ := by
  cases j with
  | zero => exact w519579 c Z w512847 hZ' _
  | succ n => exact w486477 c Z w512847 hZ' n _

private theorem w379934 {A' B' A B Y' Y V' V : Scheme.{u}}
    (w235375 : A' = Y') (w791086 : B' = V') (e0 : A = Y) (e1 : B = V)
    {s' : V' ⟶ Y'} {ψ : Y' ⟶ Y} {m : V' ⟶ V} {s : V ⟶ Y}
    (hw : m ≫ s = s' ≫ ψ)
    {L1 : B' ⟶ A'} {L2 : A' ⟶ A} {w588463 : B' ⟶ B} {w678882 : B ⟶ A}
    (w831488 : HEq L1 s') (hL2 : HEq L2 ψ) (hR1 : HEq w588463 m) (w043364 : HEq w678882 s) :
    L1 ≫ L2 = w588463 ≫ w678882 := by
  subst w235375
  subst w791086
  subst e0
  subst e1
  have h1 : L1 = s' := eq_of_heq w831488
  have h2 : L2 = ψ := eq_of_heq hL2
  have h3 : w588463 = m := eq_of_heq hR1
  have h4 : w678882 = s := eq_of_heq w043364
  rw [h1, h2, h3, h4, hw]

private theorem w557389 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (w512847 : w718279 (𝟙 Y) Z) (d : w389887 Y) (n : ℕ) :
    (w389887.w705578 Z w512847 d).v751272.w058096 (n + 1) = d.v751272.w058096 n := by
  rw [w389887.w901122, w389887.w901122, w389887.w492542]

private theorem w173578 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (w512847 : w718279 (𝟙 Y) Z) (d : w389887 Y) :
    (w389887.w705578 Z w512847 d).v751272.w058096 0 = d.v751272.w011900 0 := by
  rw [w389887.w901122, w389887.w991095, w129261.w019596,
    w389887.w635713]

private theorem w799248 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (w512847 : w718279 (𝟙 Y) Z) (d : w389887 Y) (m : ℕ) (h : 0 ≤ m) :
    (w389887.w705578 Z w512847 d).v751272.v105279 h =
      (w389887.w705578 Z w512847 d).v751272.w011900 m := by
  rw [w129261.w521459, w389887.w635713, w389887.w879913,
    Iso.refl_hom]
  exact (Category.comp_id _).symm

private theorem w006216 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (w512847 : w718279 (𝟙 Y) Z) (d : w389887 Y) (n : ℕ) (h : n + 1 ≤ n + 1 + 1)
    (h' : n ≤ n + 1) :
    (w389887.w705578 Z w512847 d).v751272.v105279 h = d.v751272.v105279 h' :=
  ((w129261.w576399 (w389887.w705578 Z w512847 d).v751272 (n + 1)).symm.trans
      (w557389 Z w512847 d n)).trans
    (w129261.w576399 d.v751272 n)

private theorem w293352 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (w512847 : w718279 (𝟙 Y) Z) (d : w389887 Y) {a b : ℕ} (hab : a ≤ b)
    (h : a + 1 ≤ b + 1) :
    (w389887.w705578 Z w512847 d).v751272.v105279 h = d.v751272.v105279 hab := by
  revert h
  induction b, hab using Nat.le_induction with
  | base =>
      intro h
      exact (w129261.w711817 (w389887.w705578 Z w512847 d).v751272 h).trans
        (w129261.w711817 d.v751272 (le_refl a)).symm
  | succ m hm ih =>
      intro h
      have e1 : (w389887.w705578 Z w512847 d).v751272.v105279 (Nat.add_le_add_right hm 1) =
          d.v751272.v105279 hm := ih (Nat.add_le_add_right hm 1)
      have e2 : (w389887.w705578 Z w512847 d).v751272.v105279 (Nat.le_succ (m + 1)) =
          d.v751272.v105279 (Nat.le_succ m) :=
        w006216 Z w512847 d m (Nat.le_succ (m + 1)) (Nat.le_succ m)
      have w694113 : (w389887.w705578 Z w512847 d).v751272.v105279 h =
          (w389887.w705578 Z w512847 d).v751272.v105279 (Nat.le_succ (m + 1)) ≫
            (w389887.w705578 Z w512847 d).v751272.v105279 (Nat.add_le_add_right hm 1) :=
        (w129261.w579160 (w389887.w705578 Z w512847 d).v751272
          (Nat.add_le_add_right hm 1) (Nat.le_succ (m + 1))).symm
      rw [w694113, e1, e2]
      exact w129261.w579160 d.v751272 hm (Nat.le_succ m)

private theorem w290936 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (w389887.w705578 (Z.comap φ) hZ' d').v751272.length) :
    (w389887.w705578 (Z.comap φ) hZ' d').v751272.w058096 j ≫
        w589992 c Z w512847 hZ' j (le_of_lt hj) =
      w589992 c Z w512847 hZ' (j + 1) hj ≫
        (w389887.w705578 Z w512847 d).v751272.v105279
          (le_of_lt (w383760 c Z w512847 hZ' j hj)) := by
  cases j with
  | zero =>
      have hlen : 0 ≤ d'.v751272.length := Nat.zero_le _
      refine w379934 (w439135 (Z.comap φ) hZ' d')
        (w521613 (Z.comap φ) hZ' d' 0)
        (w439135 Z w512847 d)
        (w521613 Z w512847 d (c.idx 0))
        ((c.isPullback 0 hlen).w) ?_ ?_ ?_ ?_
      · exact heq_of_eq (w173578 (Z.comap φ) hZ' d')
      · exact heq_of_eq (w372547 c Z w512847 hZ' (le_of_lt hj))
      · exact heq_of_eq (w867198 c Z w512847 hZ' 0 hj hlen)
      · exact heq_of_eq ((w799248 Z w512847 d (c.idx 0 + 1) (Nat.zero_le _)).trans
          (w701024 Z w512847 d (c.idx 0)))
  | succ n =>
      have hn : n < d'.v751272.length := by
        have hlen := w345325 (Z.comap φ) hZ' d'
        omega
      refine w379934 (w521613 (Z.comap φ) hZ' d' n)
        (w521613 (Z.comap φ) hZ' d' (n + 1))
        (w521613 Z w512847 d (c.idx n))
        (w521613 Z w512847 d (c.idx (n + 1)))
        ((c.step n hn).symm) ?_ ?_ ?_ ?_
      · exact heq_of_eq (w557389 (Z.comap φ) hZ' d' n)
      · exact heq_of_eq (w867198 c Z w512847 hZ' n (le_of_lt hj) (le_of_lt hn))
      · exact heq_of_eq (w867198 c Z w512847 hZ' (n + 1) hj hn)
      · exact heq_of_eq (w293352 Z w512847 d (le_of_lt (c.w521986 n hn))
          (Nat.add_le_add_right (le_of_lt (c.w521986 n hn)) 1))

private theorem w206441 {A A' B B' : Scheme.{u}} (hA : A' = A) (hB : B = B')
    (g : A ⟶ B) (J : B.IdealSheafData) (K : A.IdealSheafData) (hK : K = J.comap g)
    (J' : A'.IdealSheafData) (w961230 : B'.IdealSheafData)
    (w531709 : HEq w961230 J) (hJ' : HEq J' K) :
    J' = w961230.comap (eqToHom hA ≫ g ≫ eqToHom hB) := by
  subst hA
  subst hB
  have e1 : w961230 = J := eq_of_heq w531709
  have e2 : J' = K := eq_of_heq hJ'
  rw [e1, e2, hK]
  simp

private theorem w289140 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (w389887.w705578 (Z.comap φ) hZ' d').v751272.length) :
    (w389887.w705578 (Z.comap φ) hZ' d').v751272.center j =
      ((w389887.w705578 Z w512847 d).v751272.center (w473737 c.idx j)).comap
        (w589992 c Z w512847 hZ' j (le_of_lt hj)) := by
  cases j with
  | zero =>
      refine w206441 (w439135 (Z.comap φ) hZ' d')
        (w439135 Z w512847 d).symm φ Z (Z.comap φ) rfl
        ((w389887.w705578 (Z.comap φ) hZ' d').v751272.center 0)
        ((w389887.w705578 Z w512847 d).v751272.center 0) ?_ ?_
      · exact heq_of_eq ((w389887.w459070 (w389887.w705578 Z w512847 d) 0).trans
          (w389887.w017171 Z w512847 d))
      · exact heq_of_eq
          ((w389887.w459070 (w389887.w705578 (Z.comap φ) hZ' d') 0).trans
            (w389887.w017171 (Z.comap φ) hZ' d'))
  | succ n =>
      have hlen : (w389887.w705578 (Z.comap φ) hZ' d').v751272.length
          = d'.v751272.length + 1 := w345325 (Z.comap φ) hZ' d'
      have hn' : n < d'.v751272.length := by omega
      refine w206441 (w521613 (Z.comap φ) hZ' d' n)
        (w521613 Z w512847 d (c.idx n)).symm (c.map n (le_of_lt hn'))
        (d.v751272.center (c.idx n)) (d'.v751272.center n) (c.w056331 n hn')
        ((w389887.w705578 (Z.comap φ) hZ' d').v751272.center (n + 1))
        ((w389887.w705578 Z w512847 d).v751272.center (c.idx n + 1)) ?_ ?_
      · exact heq_of_eq
          ((w389887.w459070 (w389887.w705578 Z w512847 d) (c.idx n + 1)).trans
            ((w389887.w004547 Z w512847 d (c.idx n)).trans
              (w389887.w459070 d (c.idx n)).symm))
      · exact heq_of_eq
          ((w389887.w459070 (w389887.w705578 (Z.comap φ) hZ' d') (n + 1)).trans
            ((w389887.w004547 (Z.comap φ) hZ' d' n).trans
              (w389887.w459070 d' n).symm))

private theorem w248645 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w880133 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ)) (w713276 : Z.comap φ ≠ ⊤) (j : ℕ)
    (hj : j < (w389887.w705578 (Z.comap φ) hZ' d').v751272.length) :
    (w389887.w705578 (Z.comap φ) hZ' d').v751272.center j ≠ ⊤ := by
  have hlen : (w389887.w705578 (Z.comap φ) hZ' d').v751272.length = d'.v751272.length + 1 :=
    w345325 (Z.comap φ) hZ' d'
  cases j with
  | zero =>
      have h0 : (w389887.w705578 (Z.comap φ) hZ' d').v751272.center 0 = Z.comap φ :=
        (w389887.w459070 (w389887.w705578 (Z.comap φ) hZ' d') 0).trans
          (w389887.w017171 (Z.comap φ) hZ' d')
      intro htop
      exact w713276 (h0.symm.trans htop)
  | succ n =>
      have hn : n < d'.v751272.length := by omega
      have h1 : (w389887.w705578 (Z.comap φ) hZ' d').v751272.center (n + 1) =
          d'.v751272.center n :=
        (w389887.w459070 (w389887.w705578 (Z.comap φ) hZ' d') (n + 1)).trans
          ((w389887.w004547 (Z.comap φ) hZ' d' n).trans
            (w389887.w459070 d' n).symm)
      intro htop
      exact c.w263337 n hn (h1.symm.trans htop)

private theorem w671268 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (w512847 : w718279 (𝟙 Y) Z) (d : w389887 Y) (n : ℕ) :
    (w389887.w705578 Z w512847 d).v751272.center (n + 1) = d.v751272.center n :=
  (w389887.w459070 (w389887.w705578 Z w512847 d) (n + 1)).trans
    ((w389887.w004547 Z w512847 d n).trans (w389887.w459070 d n).symm)

private theorem w491526 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ)) (i : ℕ)
    (hi : i < (w389887.w705578 Z w512847 d).v751272.length)
    (w779270 : ∀ j : ℕ, j < (w389887.w705578 (Z.comap φ) hZ' d').v751272.length →
      w473737 c.idx j ≠ i)
    (z : ↥((w389887.w705578 Z w512847 d).v751272.v482225 i))
    (hz : z ∈ ((w389887.w705578 Z w512847 d).v751272.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((w389887.w705578 Z w512847 d).v751272.w011900 i).base z := by
  have hlen' : (w389887.w705578 (Z.comap φ) hZ' d').v751272.length = d'.v751272.length + 1 :=
    w345325 (Z.comap φ) hZ' d'
  have hlen : (w389887.w705578 Z w512847 d).v751272.length = d.v751272.length + 1 :=
    w345325 Z w512847 d
  have h0 : w473737 c.idx 0 ≠ i := w779270 0 (by omega)
  rw [w598809] at h0
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨i - 1, by omega⟩
  have hn : n < d.v751272.length := by omega
  have w206066 : ∀ m : ℕ, m < d'.v751272.length → c.idx m ≠ n := by
    intro m hm hmn
    exact w779270 (m + 1) (by omega) (by rw [w130638, hmn])
  have w100591 : z ∈ (d.v751272.center n).support := by
    have hz2 := hz
    rw [w671268 Z w512847 d n] at hz2
    exact hz2
  intro heq
  refine c.omitted n hn w206066 z w100591 x' ?_
  rw [← w701024 Z w512847 d n]
  exact heq

def w705578 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ)) (w713276 : Z.comap φ ≠ ⊤) :
    w648944 φ (w389887.w705578 (Z.comap φ) hZ' d').v751272
      (w389887.w705578 Z w512847 d).v751272 where
  idx := w473737 c.idx
  map := w589992 c Z w512847 hZ'
  w042116 := w458897 c Z w512847 hZ'
  w385908 := w657556 c Z w512847 hZ'
  w521986 := w383760 c Z w512847 hZ'
  isPullback := w732207 c Z w512847 hZ'
  step := w290936 c Z w512847 hZ'
  w056331 := w289140 c Z w512847 hZ'
  w263337 := w248645 c Z w512847 hZ' w713276
  omitted := w491526 c Z w512847 hZ'

private def w385825 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.v751272.length) :
    d'.v751272.v482225 j ⟶ (w389887.w705578 Z w512847 d).v751272.v482225 (w954896 c.idx j) :=
  c.map j hj ≫ eqToHom (w521613 Z w512847 d (c.idx j)).symm

private theorem w656122 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) :
    w954896 c.idx d'.v751272.length = (w389887.w705578 Z w512847 d).v751272.length := by
  rw [w084806, w345325, c.w042116]

private theorem w144886 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (j : ℕ) (hj : j < d'.v751272.length) :
    w954896 c.idx j < (w389887.w705578 Z w512847 d).v751272.length := by
  have hlen : (w389887.w705578 Z w512847 d).v751272.length = d.v751272.length + 1 :=
    w345325 Z w512847 d
  have hc : c.idx j < d.v751272.length := c.w385908 j hj
  rw [hlen, w084806]
  omega

private theorem w586368 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w880133 : w718279 (𝟙 X) Z) (j : ℕ) (hj : j < d'.v751272.length) :
    w954896 c.idx j < w954896 c.idx (j + 1) := by
  have h : c.idx j < c.idx (j + 1) := c.w521986 j hj
  simp only [w084806]
  omega

private theorem w295510 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.v751272.length) :
    IsPullback (w385825 c Z w512847 j hj) (d'.v751272.w011900 j)
      ((w389887.w705578 Z w512847 d).v751272.w011900 (w954896 c.idx j)) φ := by
  have h1 : w385825 c Z w512847 j hj = c.map j hj := by
    show c.map j hj ≫ 𝟙 (d.v751272.v482225 (c.idx j)) = c.map j hj
    simp
  have h2 : (w389887.w705578 Z w512847 d).v751272.w011900 (w954896 c.idx j) =
      d.v751272.w011900 (c.idx j) := w701024 Z w512847 d (c.idx j)
  rw [h1, h2]
  exact c.isPullback j hj

private theorem w408191 {A B : Scheme.{u}} (f : A ⟶ B) (h : B = B) :
    f ≫ eqToHom h = f := by
  rw [eqToHom_refl, Category.comp_id]

private theorem w002009 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.v751272.length) :
    w385825 c Z w512847 j hj = c.map j hj :=
  w408191 (c.map j hj) (w521613 Z w512847 d (c.idx j)).symm

private theorem w511916 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (j : ℕ) (hj : j < d'.v751272.length) :
    d'.v751272.w058096 j ≫ w385825 c Z w512847 j (le_of_lt hj) =
      w385825 c Z w512847 (j + 1) hj ≫
        (w389887.w705578 Z w512847 d).v751272.v105279
          (le_of_lt (w586368 c Z w512847 j hj)) := by
  have h1 : w385825 c Z w512847 j (le_of_lt hj) = c.map j (le_of_lt hj) :=
    w002009 c Z w512847 j (le_of_lt hj)
  have h2 : w385825 c Z w512847 (j + 1) hj = c.map (j + 1) hj :=
    w002009 c Z w512847 (j + 1) hj
  have w127870 : (w389887.w705578 Z w512847 d).v751272.v105279
        (le_of_lt (w586368 c Z w512847 j hj)) =
      d.v751272.v105279 (le_of_lt (c.w521986 j hj)) :=
    w293352 Z w512847 d (le_of_lt (c.w521986 j hj))
      (le_of_lt (w586368 c Z w512847 j hj))
  rw [h1, h2, w127870]
  exact c.step j hj

private theorem w327255 {A B B' : Scheme.{u}} (hB : B = B') (g : A ⟶ B)
    (J : B.IdealSheafData) (J' : B'.IdealSheafData) (K : A.IdealSheafData)
    (hK : K = J.comap g) (w513829 : HEq J' J) :
    K = J'.comap (g ≫ eqToHom hB) := by
  subst hB
  have h1 : J' = J := eq_of_heq w513829
  subst h1
  rw [hK]
  simp

private theorem w816110 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (j : ℕ) (hj : j < d'.v751272.length) :
    d'.v751272.center j =
      ((w389887.w705578 Z w512847 d).v751272.center (w954896 c.idx j)).comap
        (w385825 c Z w512847 j (le_of_lt hj)) := by
  have hc : d'.v751272.center j =
      (d.v751272.center (c.idx j)).comap (c.map j (le_of_lt hj)) := c.w056331 j hj
  have w513829 : (w389887.w705578 Z w512847 d).v751272.center (c.idx j + 1) =
      d.v751272.center (c.idx j) :=
    (w389887.w459070 (w389887.w705578 Z w512847 d) (c.idx j + 1)).trans
      ((w389887.w004547 Z w512847 d (c.idx j)).trans
        (w389887.w459070 d (c.idx j)).symm)
  show d'.v751272.center j =
      ((w389887.w705578 Z w512847 d).v751272.center (c.idx j + 1)).comap
        (c.map j (le_of_lt hj) ≫ eqToHom (w521613 Z w512847 d (c.idx j)).symm)
  exact w327255 (w521613 Z w512847 d (c.idx j)).symm
    (c.map j (le_of_lt hj)) (d.v751272.center (c.idx j))
    ((w389887.w705578 Z w512847 d).v751272.center (c.idx j + 1))
    (d'.v751272.center j) hc (heq_of_eq w513829)

private theorem w557953 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (_Z : X.IdealSheafData)
    (w880133 : w718279 (𝟙 X) _Z) (j : ℕ) (hj : j < d'.v751272.length) :
    d'.v751272.center j ≠ ⊤ := c.w263337 j hj

private theorem w113168 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (htop : Z.comap φ = ⊤) (i : ℕ)
    (hi : i < (w389887.w705578 Z w512847 d).v751272.length)
    (w779270 : ∀ j : ℕ, j < d'.v751272.length → w954896 c.idx j ≠ i)
    (z : ↥((w389887.w705578 Z w512847 d).v751272.v482225 i))
    (hz : z ∈ ((w389887.w705578 Z w512847 d).v751272.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((w389887.w705578 Z w512847 d).v751272.w011900 i).base z := by
  have hlen : (w389887.w705578 Z w512847 d).v751272.length = d.v751272.length + 1 :=
    w345325 Z w512847 d
  cases i with
  | zero =>
      intro heq
      have hc0 : (w389887.w705578 Z w512847 d).v751272.center 0 = Z :=
        (w389887.w459070 (w389887.w705578 Z w512847 d) 0).trans
          (w389887.w017171 Z w512847 d)
      have w023101 : z ∈ Z.support := by
        rw [hc0] at hz
        exact hz
      have hst : (w389887.w705578 Z w512847 d).v751272.w011900 0 = 𝟙 X :=
        w262604 Z w512847 d
      have hb : φ.base x' ∈ Z.support := by
        rw [heq, hst]
        exact w023101
      have hmem : x' ∈ (Z.comap φ).support :=
        AlgebraicGeometry.Scheme.IdealSheafData.w987728.mpr hb
      exact AlgebraicGeometry.Scheme.IdealSheafData.w768424
        (Z.comap φ) x' hmem htop
  | succ n =>
      have hn : n < d.v751272.length := by omega
      have w206066 : ∀ m : ℕ, m < d'.v751272.length → c.idx m ≠ n := by
        intro m hm hmn
        exact w779270 m hm (by rw [w084806, hmn])
      have w100591 : z ∈ (d.v751272.center n).support := by
        have hz2 := hz
        rw [w671268 Z w512847 d n] at hz2
        exact hz2
      intro heq
      refine c.omitted n hn w206066 z w100591 x' ?_
      rw [← w701024 Z w512847 d n]
      exact heq

def w259422 {φ : X' ⟶ X} {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    w648944 φ d'.v751272 (w389887.w705578 Z w512847 d).v751272 where
  idx := w954896 c.idx
  map := w385825 c Z w512847
  w042116 := w656122 c Z w512847
  w385908 := w144886 c Z w512847
  w521986 := w586368 c Z w512847
  isPullback := w295510 c Z w512847
  step := w511916 c Z w512847
  w056331 := w816110 c Z w512847
  w263337 := w557953 c Z w512847
  omitted := w113168 c Z w512847 htop

end w648944

theorem w543961.w705578 {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : w389887 X'}
    {d : w389887 X} (h : w543961 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ)) (w713276 : Z.comap φ ≠ ⊤) :
    w543961 φ (w389887.w705578 (Z.comap φ) hZ' d').v751272
      (w389887.w705578 Z w512847 d).v751272 := by
  obtain ⟨c⟩ := h.w469216
  exact (c.w705578 Z w512847 hZ' w713276).w030392

theorem w543961.w259422 {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : w389887 X'}
    {d : w389887 X} (h : w543961 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    w543961 φ d'.v751272 (w389887.w705578 Z w512847 d).v751272 := by
  obtain ⟨c⟩ := h.w469216
  exact (c.w259422 Z w512847 htop).w030392

private def w936720 {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : w389887 X'}
    {d : w389887 X} (Z : X.IdealSheafData) (w512847 : w718279 (𝟙 X) Z)
    (hZ' : w718279 (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.v751272.length → (d'.v751272.v482225 i ⟶ d.v751272.v482225 i)) :
    ∀ i : ℕ, i ≤ (w389887.w705578 (Z.comap φ) hZ' d').v751272.length →
      ((w389887.w705578 (Z.comap φ) hZ' d').v751272.v482225 i ⟶
        (w389887.w705578 Z w512847 d).v751272.v482225 i)
  | 0, _ =>
      eqToHom (w648944.w439135 (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (w648944.w439135 Z w512847 d).symm
  | (n + 1), h =>
      eqToHom (w648944.w521613 (Z.comap φ) hZ' d' n) ≫
        σ n (w648944.w659002 (Z.comap φ) hZ' d' n h) ≫
        eqToHom (w648944.w521613 Z w512847 d n).symm

private theorem w998274 {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : w389887 X'}
    {d : w389887 X} (Z : X.IdealSheafData) (w512847 : w718279 (𝟙 X) Z)
    (hZ' : w718279 (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.v751272.length → (d'.v751272.v482225 i ⟶ d.v751272.v482225 i))
    (h : 0 ≤ (w389887.w705578 (Z.comap φ) hZ' d').v751272.length) :
    w936720 φ Z w512847 hZ' σ 0 h = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem w373881 {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : w389887 X'}
    {d : w389887 X} (Z : X.IdealSheafData) (w512847 : w718279 (𝟙 X) Z)
    (hZ' : w718279 (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.v751272.length → (d'.v751272.v482225 i ⟶ d.v751272.v482225 i)) (n : ℕ)
    (h : n + 1 ≤ (w389887.w705578 (Z.comap φ) hZ' d').v751272.length)
    (hn : n ≤ d'.v751272.length) :
    w936720 φ Z w512847 hZ' σ (n + 1) h = σ n hn := by
  show 𝟙 (d'.v751272.v482225 n) ≫ σ n hn ≫ 𝟙 (d.v751272.v482225 n) = σ n hn
  simp

private theorem w396562 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (w512847 : w718279 (𝟙 Y) Z) (d : w389887 Y) :
    (w389887.w705578 Z w512847 d).v751272.isoZero.hom = 𝟙 Y := by
  rw [w389887.w635713, w389887.w879913, Iso.refl_hom]

private theorem w055965 {A B P Q : Scheme.{u}} (w188036 : P = A) (w137746 : Q = B)
    (ψ : A ⟶ B) (I : Q ⟶ B) (J : P ⟶ A) (hI : HEq I (𝟙 B)) (w513829 : HEq J (𝟙 A)) :
    (eqToHom w188036 ≫ ψ ≫ eqToHom w137746.symm) ≫ I = J ≫ ψ := by
  subst w188036
  subst w137746
  have h1 := eq_of_heq hI
  have h2 := eq_of_heq w513829
  rw [h1, h2]
  simp

private theorem w260922 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (w512847 : w718279 (𝟙 Y) Z) (d : w389887 Y) :
    (w389887.w705578 Z w512847 d).v751272.w058096 0 = d.v751272.isoZero.hom := by
  rw [w389887.w901122, w389887.w991095, w389887.w635713]

private theorem w017171 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (w512847 : w718279 (𝟙 Y) Z) (d : w389887 Y) :
    (w389887.w705578 Z w512847 d).v751272.center 0 = Z :=
  (w389887.w459070 (w389887.w705578 Z w512847 d) 0).trans
    (w389887.w017171 Z w512847 d)

private theorem w044851 {P Q R S : Scheme.{u}} {f f' : P ⟶ Q} {g g' : P ⟶ R}
    {h h' : Q ⟶ S} {k k' : R ⟶ S} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f' g' h' k') : IsPullback f g h k := by
  rw [hf, hg, hh, hk]
  exact H

theorem w095652.w705578 {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : w389887 X'}
    {d : w389887 X} (h : w095652 φ d'.v751272 d.v751272) (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X') (Z.comap φ)) :
    w095652 φ (w389887.w705578 (Z.comap φ) hZ' d').v751272
      (w389887.w705578 Z w512847 d).v751272 := by
  obtain ⟨hlen, σ, h0, hpb, w362383⟩ := h
  refine ⟨?_, w936720 φ Z w512847 hZ' σ, ?_, ?_, ?_⟩
  · rw [w648944.w345325 (Z.comap φ) hZ' d',
      w648944.w345325 Z w512847 d, hlen]
  · exact w055965
      (w648944.w439135 (Z.comap φ) hZ' d')
      (w648944.w439135 Z w512847 d) φ
      ((w389887.w705578 Z w512847 d).v751272.isoZero.hom)
      ((w389887.w705578 (Z.comap φ) hZ' d').v751272.isoZero.hom)
      (heq_of_eq (w396562 Z w512847 d))
      (heq_of_eq (w396562 (Z.comap φ) hZ' d'))
  · intro i hi
    cases i with
    | zero =>
        have hz : (0 : ℕ) ≤ d'.v751272.length := Nat.zero_le _
        have hsq : IsPullback (σ 0 hz) d'.v751272.isoZero.hom d.v751272.isoZero.hom φ :=
          (IsPullback.of_horiz_isIso ⟨h0.symm⟩).flip
        exact w044851 (w373881 φ Z w512847 hZ' σ 0 hi hz)
          (w260922 (Z.comap φ) hZ' d') (w260922 Z w512847 d)
          (w998274 φ Z w512847 hZ' σ hi.le) hsq
    | succ n =>
        have hlen' : (w389887.w705578 (Z.comap φ) hZ' d').v751272.length
            = d'.v751272.length + 1 := w648944.w345325 (Z.comap φ) hZ' d'
        have hn : n < d'.v751272.length := by omega
        exact w044851 (w373881 φ Z w512847 hZ' σ (n + 1) hi hn)
          (w648944.w557389 (Z.comap φ) hZ' d' n)
          (w648944.w557389 Z w512847 d n)
          (w373881 φ Z w512847 hZ' σ n hi.le hn.le) (hpb n hn)
  · intro i hi
    cases i with
    | zero =>
        exact w648944.w206441
          (w648944.w439135 (Z.comap φ) hZ' d')
          (w648944.w439135 Z w512847 d).symm φ Z (Z.comap φ) rfl
          ((w389887.w705578 (Z.comap φ) hZ' d').v751272.center 0)
          ((w389887.w705578 Z w512847 d).v751272.center 0)
          (heq_of_eq (w017171 Z w512847 d))
          (heq_of_eq (w017171 (Z.comap φ) hZ' d'))
    | succ n =>
        have hlen' : (w389887.w705578 (Z.comap φ) hZ' d').v751272.length
            = d'.v751272.length + 1 := w648944.w345325 (Z.comap φ) hZ' d'
        have hn : n < d'.v751272.length := by omega
        exact w648944.w206441
          (w648944.w521613 (Z.comap φ) hZ' d' n)
          (w648944.w521613 Z w512847 d n).symm (σ n hn.le)
          (d.v751272.center n) (d'.v751272.center n) (w362383 n hn)
          ((w389887.w705578 (Z.comap φ) hZ' d').v751272.center (n + 1))
          ((w389887.w705578 Z w512847 d).v751272.center (n + 1))
          (heq_of_eq (w648944.w671268 Z w512847 d n))
          (heq_of_eq (w648944.w671268 (Z.comap φ) hZ' d' n))

end w947660

end
