import Mathlib
import R.M92452
import R.M98547
import R.M04576
import R.M17658
import R.M88987
import R.M04054
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace w947660

namespace w389887

variable {X : Scheme.{u}}

def v105279 (d : w389887 X) {i i' : ℕ} (h : i ≤ i') : d.obj i' ⟶ d.obj i :=
  d.v751272.v105279 h

theorem w969356 (d : w389887 X) {i i' : ℕ} (h : i ≤ i') :
    d.v751272.v105279 h = d.v105279 h := rfl

theorem v966372 (d : w389887 X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    d.v105279 hjl ≫ d.v105279 hij = d.v105279 (hij.trans hjl) :=
  d.v751272.w579160 hij hjl

theorem w206739 (d : w389887 X) (i : ℕ) : d.v105279 (le_refl i) = 𝟙 (d.obj i) := by
  exact d.v751272.w841421 (le_refl i)

theorem w855945 (d : w389887 X) (i : ℕ) : d.v105279 (Nat.le_succ i) = d.map i := by
  have h1 : d.v751272.w058096 i = d.map i := d.w901122 i
  have h2 : d.v751272.w058096 i = d.v751272.v105279 (Nat.le_succ i) :=
    d.v751272.w576399 i
  exact h2.symm.trans h1

@[reassoc]
theorem w685193 (d : w389887 X) (n : ℕ) :
    d.v105279 (Nat.zero_le n) ≫ d.isoZero.hom = d.proj n := by
  have h := d.v751272.w521459 n
  rw [w389887.w553969, w389887.w969356, w389887.w635713] at h
  exact h.symm

private theorem w912814 (s : w389887 X) (t : w389887 (s.obj s.length)) :
    (s.v986445 t).obj (s.length + 0) = s.obj s.length := by
  have h : s.length + 0 ≤ s.length := le_of_eq (Nat.add_zero _)
  exact (w010241 s t h).trans (congrArg s.obj (Nat.add_zero _))

private theorem w061351 (s : w389887 X) (t : w389887 (s.obj s.length))
    (i : ℕ) : (s.v986445 t).obj (s.length + (i + 1)) = t.obj (i + 1) := by
  have h : s.length < s.length + (i + 1) := by omega
  have h2 : s.length + (i + 1) - s.length = i + 1 := by omega
  rw [w137267 s t h, h2]

def w609150 (s : w389887 X) (t : w389887 (s.obj s.length)) :
    ∀ i : ℕ, (s.v986445 t).obj (s.length + i) ≅ t.obj i
  | 0 => eqToIso (w912814 s t) ≪≫ t.isoZero.symm
  | (i + 1) => eqToIso (w061351 s t i)

private theorem w510493 {Y : Scheme.{u}} (d : w389887 Y) {U V : Scheme.{u}}
    (h1 : U = d.obj 1) (h2 : Y = V) (h3 : V = Y) (h4 : U = d.obj 1) :
    (eqToHom h1 ≫ d.map 0 ≫ d.isoZero.hom ≫ eqToHom h2) ≫ eqToHom h3 ≫ d.isoZero.inv =
      eqToHom h4 ≫ d.map 0 := by
  subst h2
  simp

private theorem w394631 {Y : Scheme.{u}} (d : w389887 Y) {a b : ℕ} (hab : a = b)
    {U V : Scheme.{u}} (hU : U = d.obj (a + 1)) (hV : V = d.obj a)
    (e1 : V = d.obj b) (e2 : U = d.obj (b + 1)) :
    (eqToHom hU ≫ d.map a ≫ eqToHom hV.symm) ≫ eqToHom e1 = eqToHom e2 ≫ d.map b := by
  subst hab
  subst hU
  subst hV
  simp

private theorem w818361 (s : w389887 X) (t : w389887 (s.obj s.length)) :
    (s.v986445 t).map s.length ≫ (w609150 s t 0).hom =
      (w609150 s t 1).hom ≫ t.map 0 := by
  rw [w078445 s t]
  exact w510493 t (w850692 s t)
    (w010241 s t (le_refl s.length)).symm (w912814 s t)
    (w061351 s t 0)

private theorem w106598 (s : w389887 X) (t : w389887 (s.obj s.length)) (k : ℕ) :
    (s.v986445 t).map (s.length + (k + 1)) ≫ (w609150 s t (k + 1)).hom =
      (w609150 s t (k + 1 + 1)).hom ≫ t.map (k + 1) := by
  have hgt : s.length < s.length + (k + 1) := by omega
  have hab : s.length + (k + 1) - s.length = k + 1 := by omega
  rw [w971771 s t hgt]
  exact w394631 t hab (w783164 s t hgt) (w137267 s t hgt)
    (w061351 s t k) (w061351 s t (k + 1))

@[reassoc]
theorem w671739 (s : w389887 X) (t : w389887 (s.obj s.length)) (i : ℕ) :
    (s.v986445 t).map (s.length + i) ≫ (w609150 s t i).hom =
      (w609150 s t (i + 1)).hom ≫ t.map i := by
  cases i with
  | zero => exact w818361 s t
  | succ k => exact w106598 s t k

@[reassoc]
theorem w397000 (s : w389887 X) (t : w389887 (s.obj s.length)) {i i' : ℕ}
    (h : i ≤ i') :
    (s.v986445 t).v105279 (Nat.add_le_add_left h s.length) ≫ (w609150 s t i).hom =
      (w609150 s t i').hom ≫ t.v105279 h := by
  induction i', h using Nat.le_induction with
  | base =>
      rw [w206739, w206739, Category.id_comp, Category.comp_id]
  | succ n hn ih =>
      have e1 : (s.v986445 t).v105279 (Nat.le_succ (s.length + n)) ≫
            (s.v986445 t).v105279 (Nat.add_le_add_left hn s.length) =
          (s.v986445 t).v105279 (Nat.add_le_add_left (Nat.le_succ_of_le hn) s.length) :=
        (s.v986445 t).v966372 (Nat.add_le_add_left hn s.length) (Nat.le_succ (s.length + n))
      have e2 : (s.v986445 t).v105279 (Nat.le_succ (s.length + n)) =
          (s.v986445 t).map (s.length + n) :=
        (s.v986445 t).w855945 (s.length + n)
      have w694113 : t.v105279 (Nat.le_succ n) ≫ t.v105279 hn = t.v105279 (Nat.le_succ_of_le hn) :=
        t.v966372 hn (Nat.le_succ n)
      have w033666 : t.v105279 (Nat.le_succ n) = t.map n := t.w855945 n
      calc (s.v986445 t).v105279 (Nat.add_le_add_left (Nat.le_succ_of_le hn) s.length) ≫
            (w609150 s t i).hom
          = ((s.v986445 t).map (s.length + n) ≫
              (s.v986445 t).v105279 (Nat.add_le_add_left hn s.length)) ≫
              (w609150 s t i).hom := by
            rw [← e2, e1]
        _ = (s.v986445 t).map (s.length + n) ≫
              ((s.v986445 t).v105279 (Nat.add_le_add_left hn s.length) ≫ (w609150 s t i).hom) :=
            Category.assoc _ _ _
        _ = (s.v986445 t).map (s.length + n) ≫ ((w609150 s t n).hom ≫ t.v105279 hn) := by
            rw [ih]
        _ = ((s.v986445 t).map (s.length + n) ≫ (w609150 s t n).hom) ≫ t.v105279 hn :=
            (Category.assoc _ _ _).symm
        _ = ((w609150 s t (n + 1)).hom ≫ t.map n) ≫ t.v105279 hn := by
            rw [w671739]
        _ = (w609150 s t (n + 1)).hom ≫ (t.map n ≫ t.v105279 hn) := Category.assoc _ _ _
        _ = (w609150 s t (n + 1)).hom ≫ t.v105279 (Nat.le_succ_of_le hn) := by
            rw [← w033666, w694113]

end w389887

structure w648944 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w129261 X')
    (s : w129261 X) where
  idx : ℕ → ℕ
  map : ∀ j : ℕ, j ≤ s'.length → (s'.v482225 j ⟶ s.v482225 (idx j))
  w042116 : idx s'.length = s.length
  w385908 : ∀ j : ℕ, j < s'.length → idx j < s.length
  w521986 : ∀ j : ℕ, j < s'.length → idx j < idx (j + 1)
  isPullback : ∀ (j : ℕ) (hj : j ≤ s'.length),
    IsPullback (map j hj) (s'.w011900 j) (s.w011900 (idx j)) φ
  step : ∀ (j : ℕ) (hj : j < s'.length),
    s'.w058096 j ≫ map j (le_of_lt hj) =
      map (j + 1) hj ≫ s.v105279 (le_of_lt (w521986 j hj))
  w056331 : ∀ (j : ℕ) (hj : j < s'.length),
    s'.center j = (s.center (idx j)).comap (map j (le_of_lt hj))
  w263337 : ∀ j : ℕ, j < s'.length → s'.center j ≠ ⊤
  omitted : ∀ (i : ℕ), i < s.length → (∀ j : ℕ, j < s'.length → idx j ≠ i) →
    ∀ z : ↥(s.v482225 i), z ∈ (s.center i).support → ∀ x' : ↥X',
      φ.base x' ≠ (s.w011900 i).base z

namespace w648944

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

def v387898 {s' : w129261 X'} {s : w129261 X} (c : w648944 φ s' s) :
    s'.v482225 s'.length ⟶ s.v482225 s.length :=
  c.map s'.length le_rfl ≫ eqToHom (congrArg s.v482225 c.w042116)

private theorem w377108 {A B Y : Scheme.{u}} {ψ : B ⟶ A} {t : w129261 A}
    {n m : ℕ} (hn : n = m) (f : Y ⟶ t.v482225 n) (g : Y ⟶ B)
    (h : IsPullback f g (t.w011900 n) ψ) :
    IsPullback (f ≫ eqToHom (congrArg t.v482225 hn)) g (t.w011900 m) ψ := by
  subst hn
  rw [eqToHom_refl, Category.comp_id]
  exact h

theorem w387715 {s' : w129261 X'} {s : w129261 X}
    (c : w648944 φ s' s) :
    IsPullback c.v387898 (s'.w011900 s'.length) (s.w011900 s.length) φ := by
  show IsPullback (c.map s'.length le_rfl ≫ eqToHom (congrArg s.v482225 c.w042116))
      (s'.w011900 s'.length) (s.w011900 s.length) φ
  exact w377108 c.w042116 _ _ (c.isPullback s'.length le_rfl)

private theorem w600757 {s' : w129261 X'} {s : w129261 X}
    (c : w648944 φ s' s) :
    ∀ i j : ℕ, j ≤ s'.length → i < j → c.idx i < c.idx j := by
  intro i j
  induction j with
  | zero => intro _ h; exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
      intro hn hij
      have hn' : n < s'.length := Nat.lt_of_succ_le hn
      have w424931 : c.idx n < c.idx (n + 1) := c.w521986 n hn'
      by_cases w869464 : i < n
      · exact lt_trans (ih (le_of_lt hn') w869464) w424931
      · have w278394 : i = n := by omega
        subst w278394
        exact w424931

private theorem w593774 {Y Z W : Scheme.{u}} (f : Y ⟶ W) (g : Z ⟶ W)
    (x : ↥(pullback f g)) :
    f.base ((pullback.fst f g).base x) = g.base ((pullback.snd f g).base x) := by
  have h : (pullback.fst f g ≫ f).base x = (pullback.snd f g ≫ g).base x := by
    rw [pullback.condition]
  simpa using h

private theorem w342896 {Y : Scheme.{u}} (J : Y.IdealSheafData) (h : J ≠ ⊤) :
    ∃ x : ↥Y, x ∈ J.support := by
  by_contra hc
  push Not at hc
  have hb : J.support = ⊥ := by
    ext y
    simpa using hc y
  exact h ((AlgebraicGeometry.Scheme.IdealSheafData.support_eq_bot_iff J).mp hb)

private def w690704 {s' : w129261 X'} {s : w129261 X} (c : w648944 φ s' s)
    (i : ℕ) (hi : i ≤ s'.length) : s'.v482225 i ≅ pullback φ (s.w011900 (c.idx i)) :=
  ((c.isPullback i hi).flip).isoPullback

private theorem w761538 {s' : w129261 X'} {s : w129261 X}
    (c : w648944 φ s' s) (i : ℕ) (hi : i ≤ s'.length) :
    (w690704 c i hi).hom ≫ pullback.fst φ (s.w011900 (c.idx i)) = s'.w011900 i :=
  IsPullback.isoPullback_hom_fst _

private theorem w859350 {s' : w129261 X'} {s : w129261 X}
    (c : w648944 φ s' s) (i : ℕ) (hi : i ≤ s'.length) :
    (w690704 c i hi).hom ≫ pullback.snd φ (s.w011900 (c.idx i)) = c.map i hi :=
  IsPullback.isoPullback_hom_snd _

theorem w030392 {s' : w129261 X'} {s : w129261 X}
    (c : w648944 φ s' s) : w543961 φ s' s := by
  refine ⟨c.idx, fun i hi => w690704 c i hi, c.w385908, w600757 c, c.w042116,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    constructor
    · rintro ⟨x, hx⟩
      by_contra hcon
      push Not at hcon
      exact c.omitted i hi hcon _ (Scheme.IdealSheafData.w987728.mp hx) _
        (w593774 φ (s.w011900 i) x)
    · rintro ⟨j, hj, rfl⟩
      refine w342896 _ ?_
      intro htop
      refine c.w263337 j hj ?_
      rw [c.w056331 j hj, ← w859350 c j (le_of_lt hj),
        Scheme.IdealSheafData.comap_comp, htop,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_top]
  · intro i hi
    exact w761538 c i hi
  · intro i hi hr
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, w761538, Category.assoc, w129261.w238499,
        w761538, w129261.w576399, w129261.w258410]
    · rw [Category.assoc, w859350, Category.assoc, w129261.w823853,
        ← Category.assoc, w859350]
      exact c.step i hi
  · intro i hi
    rw [w859350]
    exact c.w056331 i hi

theorem w223315 {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (j : ℕ) (hj : j < d'.length) :
    c.idx j < d.length := by
  have h : j < d'.v751272.length := by
    rw [w389887.w390034]
    exact hj
  have h2 := c.w385908 j h
  rwa [w389887.w390034] at h2

theorem w430982 {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (j : ℕ) (hj : j < d'.length) :
    c.idx j < c.idx (j + 1) :=
  c.w521986 j (by rw [w389887.w390034]; exact hj)

theorem w547272 {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) : c.idx d'.length = d.length := by
  simpa only [w389887.w390034] using c.w042116

@[reassoc]
theorem w587747 {d' : w389887 X'} {d : w389887 X}
    (c : w648944 φ d'.v751272 d.v751272) (j : ℕ) (hj : j < d'.length) :
    d'.map j ≫ c.map j (le_of_lt hj) =
      c.map (j + 1) hj ≫ d.v105279 (le_of_lt (c.w430982 j hj)) := by
  have hj' : j < d'.v751272.length := by
    rw [w389887.w390034]
    exact hj
  have h := c.step j hj'
  rw [w389887.w901122] at h
  exact h

section w366533

def w003623 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ) : ℕ :=
  if j < s'.length then c.idx j else s.length + e.idx (j - s'.length)

theorem w142274 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ) (h : j < s'.length) :
    w003623 s t s' t' c e j = c.idx j := if_pos h

theorem w487864 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ) (h : s'.length ≤ j) :
    w003623 s t s' t' c e j = s.length + e.idx (j - s'.length) := if_neg (not_lt.2 h)

private theorem w169994 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ) (h : j < s'.length) :
    s.obj (c.idx j) = (s.v986445 t).obj (w003623 s t s' t' c e j) := by
  rw [w142274 s t s' t' c e j h]
  exact (w389887.w010241 s t (le_of_lt (c.w223315 j h))).symm

private theorem w853568 (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (j : ℕ) (h : s'.length ≤ j) :
    (s'.v986445 t').obj j = (s'.v986445 t').obj (s'.length + (j - s'.length)) := by
  have h2 : s'.length + (j - s'.length) = j := by omega
  rw [h2]

private theorem w510024 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ) (h : s'.length ≤ j) :
    (s.v986445 t).obj (s.length + e.idx (j - s'.length)) =
      (s.v986445 t).obj (w003623 s t s' t' c e j) := by
  rw [w487864 s t s' t' c e j h]

private theorem w607118 (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (j : ℕ) (hj : j ≤ s'.length + t'.length) : j - s'.length ≤ t'.length := by
  omega

def w211077 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ) (h : j < s'.length) :
    (s'.v986445 t').obj j ⟶ (s.v986445 t).obj (w003623 s t s' t' c e j) :=
  eqToHom (w389887.w010241 s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
    eqToHom (w169994 s t s' t' c e j h)

def w398602 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (i : ℕ) (hi : i ≤ t'.length) :
    (s'.v986445 t').obj (s'.length + i) ⟶ (s.v986445 t).obj (s.length + e.idx i) :=
  (w389887.w609150 s' t' i).hom ≫ e.map i hi ≫ (w389887.w609150 s t (e.idx i)).inv

def w600874 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) :
    (s'.v986445 t').obj j ⟶ (s.v986445 t).obj (w003623 s t s' t' c e j) :=
  if h : j < s'.length then w211077 s t s' t' c e j h
  else
    eqToHom (w853568 s' t' j (not_lt.1 h)) ≫
      w398602 s t s' t' c e (j - s'.length) (w607118 s' t' j hj) ≫
      eqToHom (w510024 s t s' t' c e j (not_lt.1 h))

private theorem w868965 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) :
    w003623 s t s' t' c e (s'.length + t'.length) = s.length + t.length := by
  rw [w487864 s t s' t' c e (s'.length + t'.length) (Nat.le_add_right _ _)]
  have h : s'.length + t'.length - s'.length = t'.length := by omega
  rw [h, e.w547272]

private theorem w657438 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    w003623 s t s' t' c e j < s.length + t.length := by
  by_cases h : j < s'.length
  · rw [w142274 s t s' t' c e j h]
    have hc := c.w223315 j h
    omega
  · have w112245 : s'.length ≤ j := not_lt.1 h
    rw [w487864 s t s' t' c e j w112245]
    have hlt : j - s'.length < t'.length := by omega
    have he := e.w223315 (j - s'.length) hlt
    omega

private theorem w585988 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    w003623 s t s' t' c e j < w003623 s t s' t' c e (j + 1) := by
  by_cases h : j < s'.length
  · rw [w142274 s t s' t' c e j h]
    by_cases h2 : j + 1 < s'.length
    · rw [w142274 s t s' t' c e (j + 1) h2]
      exact c.w430982 j h
    · rw [w487864 s t s' t' c e (j + 1) (by omega)]
      have hlt : c.idx j < s.length := c.w223315 j h
      omega
  · have w112245 : s'.length ≤ j := by omega
    rw [w487864 s t s' t' c             e j w112245,
      w487864 s t s' t' c e             (j + 1) (by omega)]
    have hsub : j + 1 - s'.length =     (j - s'.length) + 1 := by omega
    rw [hsub]
    have hlt : j - s'.length < t'.length := by omega
    have w424931 : e.idx (j - s'.length) < e.idx ((j - s'.length) + 1) :=
      e.w430982 (j - s'.length)         hlt
    omega

private theorem w815295 {A A' B Y Z : Scheme.{u}} (u : A' ≅ A)
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z} (h : IsPullback f g k ψ) :
    IsPullback (u.hom ≫ f) (u.hom ≫ g) k ψ := by
  have h1 : IsPullback u.hom (u.hom ≫ g) g (𝟙 Y) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h2 := h1.paste_horiz h
  simpa using h2

private theorem w738746 {A B B' Y Z : Scheme.{u}} (v : B ≅ B')
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z} (h : IsPullback f g k ψ) :
    IsPullback (f ≫ v.hom) g (v.inv ≫ k) ψ := by
  have h1 : IsPullback v.hom k (v.inv ≫ k) (𝟙 Z) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h2 := h.paste_horiz h1
  simpa using h2

private theorem w590783 {A A' B B' Y Z : Scheme.{u}} (u : A' ≅ A) (v : B ≅ B')
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z}
    {F : A' ⟶ B'} {G : A' ⟶ Y} {K : B' ⟶ Z} (h : IsPullback f g k ψ)
    (hF : F = u.hom ≫ f ≫ v.hom) (hG : G = u.hom ≫ g) (hK : K = v.inv ≫ k) :
    IsPullback F G K ψ := by
  subst hF
  subst hG
  subst hK
  exact w815295 u (w738746 v h)

private theorem w125270 {A B C D E F : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C)
    (f : C ⟶ D) (g : D ⟶ E) (w : E ⟶ F) :
    p ≫ (q ≫ f ≫ g) ≫ w = (p ≫ q) ≫ f ≫ g ≫ w := by
  simp

private theorem w092947 {Y : Scheme.{u}} (a : w389887 Y)
    (b : w389887 (a.obj a.length)) :
    (a.v986445 b).proj (a.length + 0) =
      (w389887.w609150 a b 0).hom ≫ b.proj 0 ≫ a.proj a.length := by
  have h1 := w389887.w047425 a b (le_refl a.length)
  have h2 : (w389887.w609150 a b 0).hom =
      eqToHom (w389887.w912814 a b) ≫ b.isoZero.inv := rfl
  show (a.v986445 b).proj a.length =
      (w389887.w609150 a b 0).hom ≫ b.proj 0 ≫ a.proj a.length
  rw [h1, h2, b.v161519]
  simp

private theorem w401035 {Y : Scheme.{u}} (a : w389887 Y)
    (b : w389887 (a.obj a.length)) (n : ℕ) :
    (a.v986445 b).proj (a.length + (n + 1)) =
      (w389887.w609150 a b (n + 1)).hom ≫ b.proj (n + 1) ≫ a.proj a.length := by
  have hgt : a.length < a.length + (n + 1) := by omega
  have hsub : a.length + (n + 1) - a.length = n + 1 := by omega
  have h1 := w389887.w191700 a b hgt
  have h2 := w389887.w394038 b hsub
  have h3 : (w389887.w609150 a b (n + 1)).hom =
      eqToHom (w389887.w061351 a b n) := rfl
  rw [h1, h2, h3]
  simp

private theorem w738156 {Y : Scheme.{u}} (a : w389887 Y)
    (b : w389887 (a.obj a.length)) (i : ℕ) :
    (a.v986445 b).proj (a.length + i) =
      (w389887.w609150 a b i).hom ≫ b.proj i ≫ a.proj a.length := by
  cases i with
  | zero => exact w092947 a b
  | succ n => exact w401035 a b n

private theorem w895739 {Y : Scheme.{u}} (a : w389887 Y)
    (b : w389887 (a.obj a.length)) {n i : ℕ} (hni : n = i) (hi : i ≤ a.length)
    (hobj : a.obj i = (a.v986445 b).obj n) :
    (a.v986445 b).v751272.w011900 n = eqToHom hobj.symm ≫ a.v751272.w011900 i := by
  subst hni
  have h1 := w389887.w047425 a b hi
  simp only [w389887.w553969, h1]
  rfl

private theorem w162438 {Y : Scheme.{u}} (a : w389887 Y)
    (b : w389887 (a.obj a.length)) {n i : ℕ} (hni : n = a.length + i)
    (hobj : (a.v986445 b).obj n = (a.v986445 b).obj (a.length + i)) :
    (a.v986445 b).v751272.w011900 n =
      (eqToHom hobj ≫ (w389887.w609150 a b i).hom) ≫
        b.v751272.w011900 i ≫ a.v751272.w011900 a.length := by
  subst hni
  simp only [w389887.w553969, w738156 a b i, eqToHom_refl, Category.id_comp]
  rfl

private theorem w352299 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) :
    IsPullback (w600874 s t s' t' c e j hj) ((s'.v986445 t').v751272.w011900 j)
      ((s.v986445 t).v751272.w011900 (w003623 s t s' t' c e j)) φ := by
  by_cases h : j < s'.length
  · have w428092 : w600874 s t s' t' c e j hj = w211077 s t s' t' c e j h := dif_pos h
    have hidx : w003623 s t s' t' c e j = c.idx j := w142274 s t s' t' c e j h
    have hobj : s.obj (c.idx j) = (s.v986445 t).obj (w003623 s t s' t' c e j) :=
      w169994 s t s' t' c e j h
    refine w590783 (eqToIso (w389887.w010241 s' t' (le_of_lt h)))
      (eqToIso hobj) (c.isPullback j (le_of_lt h)) ?_ ?_ ?_
    · exact w428092
    · exact w895739 s' t' (show j = j from rfl) (le_of_lt h)
        (w389887.w010241 s' t' (le_of_lt h)).symm
    · exact w895739 s t hidx (le_of_lt (c.w223315 j h)) hobj
  · have w112245 : s'.length ≤ j := not_lt.1 h
    have hji : j = s'.length + (j - s'.length) := by omega
    have hidx : w003623 s t s' t' c e j = s.length + e.idx (j - s'.length) :=
      w487864 s t s' t' c e j w112245
    have w428092 : w600874 s t s' t' c e j hj =
        eqToHom (w853568 s' t' j w112245) ≫
          w398602 s t s' t' c e (j - s'.length) (w607118 s' t' j hj) ≫
          eqToHom (w510024 s t s' t' c e j w112245) := dif_neg h
    refine w590783
      (eqToIso (w853568 s' t' j w112245) ≪≫
        w389887.w609150 s' t' (j - s'.length))
      ((w389887.w609150 s t (e.idx (j - s'.length))).symm ≪≫
        eqToIso (w510024 s t s' t' c e j w112245))
      ((e.isPullback (j - s'.length) (w607118 s' t' j hj)).paste_vert
        c.w387715) ?_ ?_ ?_
    · rw [w428092]
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
      exact w125270 _ _ _ _ _
    · exact w162438 s' t' hji (w853568 s' t' j w112245)
    · exact w162438 s t hidx (w510024 s t s' t' c e j w112245).symm

private theorem w968713 {A B C D E F : Scheme.{u}}
    (f1 : A ⟶ B) (f2 : B ⟶ C) (w207706 : C ⟶ D) (w816711 : D ⟶ E) (w337210 : E ⟶ F) :
    f1 ≫ f2 ≫ w207706 ≫ w816711 ≫ w337210 = f1 ≫ (f2 ≫ w207706) ≫ w816711 ≫ w337210 := by
  rw [Category.assoc]

private def w317222 {s' : w389887 X'} {s : w389887 X}
    (c : w648944 φ s'.v751272 s.v751272) (j : ℕ) (hj : j ≤ s'.length) :
    s'.obj j ⟶ s.obj (c.idx j) := c.map j hj

private def w350120 {s' : w389887 X'} {s : w389887 X}
    {t' : w389887 (s'.obj s'.length)} {t : w389887 (s.obj s.length)}
    {c : w648944 φ s'.v751272 s.v751272}
    (e : w648944 c.v387898 t'.v751272 t.v751272) (i : ℕ) (hi : i ≤ t'.length) :
    t'.obj i ⟶ t.obj (e.idx i) := e.map i hi

private theorem w886304 {s' : w389887 X'} {s : w389887 X}
    (c : w648944 φ s'.v751272 s.v751272) (j : ℕ) (hj : j < s'.length) :
    s'.map j ≫ w317222 c j (le_of_lt hj) =
      w317222 c (j + 1) hj ≫ s.v105279 (le_of_lt (c.w430982 j hj)) :=
  c.w587747 j hj

private theorem w531521 {s' : w389887 X'} {s : w389887 X}
    (c : w648944 φ s'.v751272 s.v751272) (j : ℕ) (hj : j < s'.length)
    {W : Scheme.{u}} (g : s.obj (c.idx j) ⟶ W) :
    s'.map j ≫ w317222 c j (le_of_lt hj) ≫ g =
      w317222 c (j + 1) hj ≫ s.v105279 (le_of_lt (c.w430982 j hj)) ≫ g := by
  rw [← Category.assoc, w886304, Category.assoc]

private theorem w199720 {s' : w389887 X'} {s : w389887 X}
    (c : w648944 φ s'.v751272 s.v751272) {a b : ℕ} (hab : a = b)
    (ha : a ≤ s'.length) (hb : b ≤ s'.length)
    (w926895 : s'.obj a = s'.obj b) (E2 : s.obj (c.idx b) = s.obj (c.idx a)) :
    w317222 c a ha = eqToHom w926895 ≫ w317222 c b hb ≫ eqToHom E2 := by
  subst hab
  simp

private theorem w447675 {s' : w389887 X'} {s : w389887 X}
    (c : w648944 φ s'.v751272 s.v751272)
    (E : s.obj (c.idx s'.length) = s.obj s.length) :
    c.v387898 = w317222 c s'.length le_rfl ≫ eqToHom E := rfl

private theorem w773105 {s' : w389887 X'} {s : w389887 X}
    {t' : w389887 (s'.obj s'.length)} {t : w389887 (s.obj s.length)}
    {c : w648944 φ s'.v751272 s.v751272}
    (e : w648944 c.v387898 t'.v751272 t.v751272) (i : ℕ) (hi : i < t'.length) :
    t'.map i ≫ w350120 e i (le_of_lt hi) =
      w350120 e (i + 1) hi ≫ t.v105279 (le_of_lt (e.w430982 i hi)) :=
  e.w587747 i hi

private theorem w686188 {s' : w389887 X'} {s : w389887 X}
    {t' : w389887 (s'.obj s'.length)} {t : w389887 (s.obj s.length)}
    {c : w648944 φ s'.v751272 s.v751272}
    (e : w648944 c.v387898 t'.v751272 t.v751272) (i : ℕ) (hi : i < t'.length)
    {W : Scheme.{u}} (g : t.obj (e.idx i) ⟶ W) :
    t'.map i ≫ w350120 e i (le_of_lt hi) ≫ g =
      w350120 e (i + 1) hi ≫ t.v105279 (le_of_lt (e.w430982 i hi)) ≫ g := by
  rw [← Category.assoc, w773105, Category.assoc]

private theorem w843425 {s' : w389887 X'} {s : w389887 X}
    {t' : w389887 (s'.obj s'.length)} {t : w389887 (s.obj s.length)}
    {c : w648944 φ s'.v751272 s.v751272}
    (e : w648944 c.v387898 t'.v751272 t.v751272) :
    w350120 e 0 (Nat.zero_le _) ≫ t.v105279 (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom =
      t'.isoZero.hom ≫ c.v387898 := by
  have e1 : t.v105279 (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom = t.v751272.w011900 (e.idx 0) :=
    (w389887.w685193 t (e.idx 0)).trans
      (w389887.w553969 t (e.idx 0)).symm
  have e2 : t'.v751272.w011900 0 = t'.isoZero.hom :=
    (w389887.w553969 t' 0).trans (w389887.v161519 t')
  have hw := (e.isPullback 0 (Nat.zero_le _)).w
  have A : w350120 e 0 (Nat.zero_le _) ≫ t.v105279 (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom =
      e.map 0 (Nat.zero_le _) ≫ t.v751272.w011900 (e.idx 0) :=
    congrArg (fun g => e.map 0 (Nat.zero_le _) ≫ g) e1
  have B : t'.v751272.w011900 0 ≫ c.v387898 = t'.isoZero.hom ≫ c.v387898 :=
    congrArg (fun g => g ≫ c.v387898) e2
  exact A.trans (hw.trans B)

private theorem w641353 {s' : w389887 X'} {s : w389887 X}
    {t' : w389887 (s'.obj s'.length)} {t : w389887 (s.obj s.length)}
    {c : w648944 φ s'.v751272 s.v751272}
    (e : w648944 c.v387898 t'.v751272 t.v751272) {W : Scheme.{u}}
    (g : s.obj s.length ⟶ W) :
    w350120 e 0 (Nat.zero_le _) ≫ t.v105279 (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom ≫ g =
      t'.isoZero.hom ≫ c.v387898 ≫ g := by
  have h := w843425 e
  calc w350120 e 0 (Nat.zero_le _) ≫ t.v105279 (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom ≫ g
      = (w350120 e 0 (Nat.zero_le _) ≫ t.v105279 (Nat.zero_le (e.idx 0)) ≫
          t.isoZero.hom) ≫ g := by
        simp only [Category.assoc]
    _ = (t'.isoZero.hom ≫ c.v387898) ≫ g := congrArg (fun m => m ≫ g) h
    _ = t'.isoZero.hom ≫ c.v387898 ≫ g := Category.assoc _ _ _

private theorem w031400 {Y : Scheme.{u}} (d : w389887 Y) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b')
    (w926895 : d.obj b = d.obj b') (E2 : d.obj a' = d.obj a) :
    d.v105279 h = eqToHom w926895 ≫ d.v105279 h' ≫ eqToHom E2 := by
  subst ha
  subst hb
  simp

private theorem w388666 {Y : Scheme.{u}} (s : w389887 Y)
    (t : w389887 (s.obj s.length)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ s.length) :
    (s.v986445 t).v105279 hab =
      eqToHom (w389887.w010241 s t hb) ≫ s.v105279 hab ≫
        eqToHom (w389887.w010241 s t (le_trans hab hb)).symm := by
  revert hb
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      rw [w389887.w206739, w389887.w206739]
      simp
  | succ m hm ih =>
      intro hb
      have w930122 : m < s.length := hb
      have hm' : m ≤ s.length := le_of_lt w930122
      rw [← w389887.v966372 (s.v986445 t) hm (Nat.le_succ m), w389887.w855945,
        w389887.w048433 s t w930122, ih hm', ← w389887.v966372 s hm (Nat.le_succ m),
        ← w389887.w855945 s m]
      simp

private theorem w961106 {Y : Scheme.{u}} (s : w389887 Y)
    (t : w389887 (s.obj s.length)) {a b : ℕ} (h : a ≤ b) (hd : s.length + a ≤ s.length + b) :
    (w389887.w609150 s t b).inv ≫ (s.v986445 t).v105279 hd =
      t.v105279 h ≫ (w389887.w609150 s t a).inv := by
  have key := w389887.w397000 s t h
  calc (w389887.w609150 s t b).inv ≫ (s.v986445 t).v105279 hd
      = (w389887.w609150 s t b).inv ≫
          ((s.v986445 t).v105279 hd ≫ (w389887.w609150 s t a).hom) ≫
            (w389887.w609150 s t a).inv := by simp
    _ = (w389887.w609150 s t b).inv ≫
          ((w389887.w609150 s t b).hom ≫ t.v105279 h) ≫
            (w389887.w609150 s t a).inv := by rw [key]
    _ = t.v105279 h ≫ (w389887.w609150 s t a).inv := by simp

private theorem w259824 {Y : Scheme.{u}} (s : w389887 Y)
    (t : w389887 (s.obj s.length)) {a b : ℕ} (h : a ≤ b) (hd : s.length + a ≤ s.length + b)
    {W : Scheme.{u}} (g : (s.v986445 t).obj (s.length + a) ⟶ W) :
    (w389887.w609150 s t b).inv ≫ (s.v986445 t).v105279 hd ≫ g =
      t.v105279 h ≫ (w389887.w609150 s t a).inv ≫ g := by
  rw [← Category.assoc, w961106 s t h hd, Category.assoc]

private theorem w363549 {Y : Scheme.{u}} (s : w389887 Y)
    (t : w389887 (s.obj s.length)) {m i : ℕ} (hm : m ≤ s.length) (h : m ≤ s.length + i) :
    (w389887.w609150 s t i).inv ≫ (s.v986445 t).v105279 h =
      t.v105279 (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.v105279 hm ≫
        eqToHom (w389887.w010241 s t hm).symm := by
  have h2 : (w389887.w609150 s t 0).inv =
      t.isoZero.hom ≫ eqToHom (w389887.w010241 s t (le_refl s.length)).symm := rfl
  have h1 : (w389887.w609150 s t i).inv ≫ (s.v986445 t).v105279 (Nat.le_add_right s.length i) =
      t.v105279 (Nat.zero_le i) ≫ (w389887.w609150 s t 0).inv :=
    w961106 s t (Nat.zero_le i) (Nat.le_add_right s.length i)
  have h3 : (s.v986445 t).v105279 hm =
      eqToHom (w389887.w010241 s t (le_refl s.length)) ≫ s.v105279 hm ≫
        eqToHom (w389887.w010241 s t hm).symm :=
    w388666 s t hm (le_refl s.length)
  calc (w389887.w609150 s t i).inv ≫ (s.v986445 t).v105279 h
      = (w389887.w609150 s t i).inv ≫
          (s.v986445 t).v105279 (Nat.le_add_right s.length i) ≫ (s.v986445 t).v105279 hm := by
        rw [w389887.v966372]
    _ = (t.v105279 (Nat.zero_le i) ≫ (w389887.w609150 s t 0).inv) ≫
          (s.v986445 t).v105279 hm := by
        rw [← Category.assoc, h1]
    _ = t.v105279 (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.v105279 hm ≫
          eqToHom (w389887.w010241 s t hm).symm := by
        rw [h2, h3]
        simp

private theorem w354324 {Y : Scheme.{u}} (s : w389887 Y)
    (t : w389887 (s.obj s.length)) {m i : ℕ} (hm : m ≤ s.length) (h : m ≤ s.length + i)
    {W : Scheme.{u}} (g : (s.v986445 t).obj m ⟶ W) :
    (w389887.w609150 s t i).inv ≫ (s.v986445 t).v105279 h ≫ g =
      t.v105279 (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.v105279 hm ≫
        eqToHom (w389887.w010241 s t hm).symm ≫ g := by
  rw [← Category.assoc, w363549 s t hm h]
  simp

private theorem w597547 {Y : Scheme.{u}} (s : w389887 Y)
    (t : w389887 (s.obj s.length)) :
    (w389887.w609150 s t 0).hom =
      eqToHom (w389887.w912814 s t) ≫ t.isoZero.inv := rfl

private def w521645 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (i : ℕ) (hi : i ≤ t'.length) :
    (s'.v986445 t').obj (s'.length + i) ⟶ (s.v986445 t).obj (s.length + e.idx i) :=
  (w389887.w609150 s' t' i).hom ≫ w350120 e i hi ≫
    (w389887.w609150 s t (e.idx i)).inv

private theorem w340135 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) {j r q : ℕ} (hr : r = q)
    (w858070 : r ≤ t'.length) (hq : q ≤ t'.length)
    (A : (s'.v986445 t').obj j = (s'.v986445 t').obj (s'.length + r))
    (B : (s.v986445 t).obj (s.length + e.idx r) = (s.v986445 t).obj (w003623 s t s' t' c e j))
    (w926895 : (s'.v986445 t').obj j = (s'.v986445 t').obj (s'.length + q))
    (E2 : (s.v986445 t).obj (s.length + e.idx q) =
      (s.v986445 t).obj (w003623 s t s' t' c e j)) :
    eqToHom A ≫ w521645 s t s' t' c e r w858070 ≫ eqToHom B =
      eqToHom w926895 ≫ w521645 s t s' t' c e q hq ≫ eqToHom E2 := by
  subst hr
  rfl

private theorem w137748 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) (h : j < s'.length)
    (A : (s'.v986445 t').obj j = s'.obj j)
    (B : s.obj (c.idx j) = (s.v986445 t).obj (w003623 s t s' t' c e j)) :
    w600874 s t s' t' c e j hj = eqToHom A ≫ w317222 c j (le_of_lt h) ≫ eqToHom B :=
  dif_pos h

private theorem w644183 (s : w389887 X)
    (t : w389887 (s.obj s.length)) (s' : w389887 X')
    (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j q : ℕ)
    (hj : j ≤ s'.length + t'.length) (w112245 : s'.length ≤ j) (w602861 : j - s'.length = q)
    (hq : q ≤ t'.length)
    (w926895 : (s'.v986445 t').obj j = (s'.v986445 t').obj (s'.length + q))
    (E2 : (s.v986445 t).obj (s.length + e.idx q) =
      (s.v986445 t).obj (w003623 s t s' t' c e j)) :
    w600874 s t s' t' c e j hj =
      eqToHom w926895 ≫ w521645 s t s' t' c e q hq ≫ eqToHom E2 := by
  have h0 : w600874 s t s' t' c e j hj =
      eqToHom (w853568 s' t' j w112245) ≫
        w521645 s t s' t' c e (j - s'.length) (w607118 s' t' j hj) ≫
        eqToHom (w510024 s t s' t' c e j w112245) := dif_neg (not_lt.2 w112245)
  exact h0.trans (w340135 s t s' t' c e w602861 (w607118 s' t' j hj) hq
    (w853568 s' t' j w112245) (w510024 s t s' t' c e j w112245) w926895 E2)

private theorem w655149 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ)
    (hj : j < s'.length + t'.length)
    (hd : w003623 s t s' t' c e j ≤ w003623 s t s' t' c e (j + 1)) :
    (s'.v986445 t').map j ≫ w600874 s t s' t' c e j (le_of_lt hj) =
      w600874 s t s' t' c e (j + 1) hj ≫ (s.v986445 t).v105279 hd := by
  by_cases hlt : j < s'.length
  · by_cases h1 : j + 1 < s'.length
    · have hcj : c.idx j < s.length := c.w223315 j hlt
      have hc1 : c.idx (j + 1) < s.length := c.w223315 (j + 1) h1
      have hmono : c.idx j ≤ c.idx (j + 1) := le_of_lt (c.w430982 j hlt)
      rw [w389887.w048433 s' t' hlt,
        w137748 s t s' t' c e j (le_of_lt hj) hlt
          (w389887.w010241 s' t' (le_of_lt hlt))
          (w169994 s t s' t' c e j hlt),
        w137748 s t s' t' c e (j + 1) hj h1
          (w389887.w010241 s' t' (le_of_lt h1))
          (w169994 s t s' t' c e (j + 1) h1),
        w031400 (s.v986445 t) (w142274 s t s' t' c e j hlt)
          (w142274 s t s' t' c e (j + 1) h1) hd hmono
          (congrArg (s.v986445 t).obj (w142274 s t s' t' c e (j + 1) h1))
          (congrArg (s.v986445 t).obj (w142274 s t s' t' c e j hlt)).symm,
        w388666 s t hmono (le_of_lt hc1)]
      simp [w531521 c j hlt]
    · have hjn : j + 1 = s'.length := by omega
      have hcj : c.idx j < s.length := c.w223315 j hlt
      have w798912 : c.idx s'.length = s.length := c.w547272
      have w989485 : c.idx (j + 1) = s.length := by rw [hjn]; exact w798912
      have w556428 : w003623 s t s' t' c e j = c.idx j := w142274 s t s' t' c e j hlt
      have hidx1 : w003623 s t s' t' c e  (j + 1) = s.length + e.idx 0 := by
        rw [w487864 s t s' t' c e         (j + 1) (le_of_eq hjn.symm),
          show j + 1 - s'.length = 0 by omega]
      have w484462 : c.idx j ≤ s.length + e.idx 0 :=
        le_trans (le_of_lt hcj) (Nat.le_add_right _ _)
      rw [w389887.w048433 s' t' hlt,
        w137748 s t s' t' c               e j (le_of_lt hj) hlt
          (w389887.w010241 s' t'          (le_of_lt hlt))
          (w169994 s t s' t' c e          j hlt),
        w644183 s t s'                    t' c e (j + 1) 0 hj (le_of_eq hjn.symm)
          (show j + 1 - s'.length = 0 by omega) (Nat.zero_le _)
          (congrArg (s'.v986445 t').obj (show j + 1 = s'.length + 0 by omega))
          (congrArg (s.v986445 t).obj hidx1.symm),
        w031400 (s.v986445 t) w556428 hidx1 hd w484462
          (congrArg (s.v986445 t).obj hidx1)
          (congrArg (s.v986445 t).obj w556428).symm]
      simp only [w521645, w597547,        Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [w354324                         s t (le_of_lt hcj) w484462, w641353 e,
        w531521 c j hlt,
        w199720 c hjn hlt le_rfl (congrArg s'.obj hjn)
          (congrArg (fun n => s.obj (c.idx n)) hjn.symm),
        w031400 s (rfl : c.idx j = c.idx  j) w989485
          (le_of_lt (c.w430982 j          hlt)) (le_of_lt hcj)
          (congrArg s.obj w989485) rfl,
        w447675 c (congrArg s.obj         w798912)]
      simp
      all_goals exact w968713 _ _         _ _ _
  · have w112245 : s'.length ≤ j := not_lt.1 hlt
    obtain ⟨q, rfl⟩ : ∃ q, j = s'.length + q := ⟨j - s'.length, by omega⟩
    have w094685 : q < t'.length := by omega
    have hmono : e.idx q < e.idx (q + 1) := e.w430982 q w094685
    have w708265 : w003623 s t s' t' c e (s'.length + q) = s.length + e.idx q := by
      rw [w487864 s t s' t' c e (s'.length + q) (Nat.le_add_right _ _),
        show s'.length + q - s'.length = q by omega]
    have w727019 : w003623 s t s' t' c e (s'.length + q + 1) = s.length + e.idx (q + 1) := by
      rw [w487864 s t s' t' c e (s'.length + q + 1) (by omega),
        show s'.length + q + 1 - s'.length = q + 1 by omega]
    rw [w644183 s t s' t' c e (s'.length + q) q (le_of_lt hj)
        (Nat.le_add_right _ _)
        (show s'.length + q - s'.length = q by omega) (le_of_lt w094685) rfl
        (congrArg (s.v986445 t).obj w708265.symm),
      w644183 s t s' t' c e (s'.length + q + 1) (q + 1) hj (by omega)
        (show s'.length + q + 1 - s'.length = q + 1 by omega) w094685 rfl
        (congrArg (s.v986445 t).obj w727019.symm),
      w031400 (s.v986445 t) w708265 w727019 hd
        (show s.length + e.idx q ≤ s.length + e.idx (q + 1) by omega)
        (congrArg (s.v986445 t).obj w727019) (congrArg (s.v986445 t).obj w708265).symm]
    simp only [w521645, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [w389887.w671739_assoc, w686188 e q w094685,
      w259824 s t (le_of_lt hmono)]

private theorem w482541 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    (s'.v986445 t').v751272.w058096 j ≫ w600874 s t s' t' c e j (le_of_lt hj) =
      w600874 s t s' t' c e (j + 1) hj ≫
        (s.v986445 t).v751272.v105279 (le_of_lt (w585988 s t s' t' c e j hj)) := by
  rw [w389887.w901122]
  exact w655149 s t s' t' c e j hj _

private theorem w989726 {A B C D : Scheme.{u}} (g : A ⟶ B) (m : B ⟶ C) (ι : D ≅ C) :
    (g ≫ m ≫ ι.inv) ≫ ι.hom = g ≫ m := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem w529292 {A B C D : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C)
    (h1 : C = D) (h2 : D = C) :
    (g ≫ f ≫ eqToHom h1) ≫ eqToHom h2 = g ≫ f := by
  subst h1
  simp only [eqToHom_refl, Category.comp_id]

private theorem w859499 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (i : ℕ) (hi : i ≤ t'.length) :
    w398602 s t s' t' c e i hi ≫ (w389887.w609150 s t (e.idx i)).hom =
      (w389887.w609150 s' t' i).hom ≫ e.map i hi :=
  w989726 (w389887.w609150 s' t' i).hom (e.map i hi)
    (w389887.w609150 s t (e.idx i))

private theorem w506227 {Y : Scheme.{u}} (d : w389887 Y) {a b : ℕ}
    (hab : a = b) {W : Scheme.{u}} (hW : W = d.obj a) (hW' : W = d.obj b) :
    (d.center a).comap (eqToHom hW) = (d.center b).comap (eqToHom hW') := by
  subst hab
  rfl

private theorem w091766 {Y : Scheme.{u}} (d : w389887 Y) {a b : ℕ}
    (hab : a = b) {Z Z' W : Scheme.{u}} (p : Z ⟶ Z') (f : Z' ⟶ W)
    (hW : W = d.obj a) (hW' : W = d.obj b) :
    (d.center a).comap (p ≫ f ≫ eqToHom hW) = (d.center b).comap (p ≫ f ≫ eqToHom hW') := by
  subst hab
  rfl

private theorem w829939 {Y : Scheme.{u}} (d : w389887 Y) {a b : ℕ}
    (hab : b = a) {Z : Scheme.{u}} (v : Z ⟶ d.obj b) (q : d.obj b = d.obj a) :
    (d.center a).comap (v ≫ eqToHom q) = (d.center b).comap v := by
  subst hab
  simp

private theorem w740952 (s : w389887 X) (t : w389887 (s.obj s.length))
    (n : ℕ) :
    (s.v986445 t).center (s.length + n) =
      (t.center n).comap (w389887.w609150 s t n).hom := by
  cases n with
  | zero =>
    refine Eq.trans (w389887.w552463 s t) ?_
    exact (Scheme.IdealSheafData.comap_comp (t.center 0)
      (eqToHom (w389887.w010241 s t (le_refl s.length))) t.isoZero.inv).symm
  | succ k =>
    have hlt : s.length < s.length + (k + 1) := by omega
    have hsub : s.length + (k + 1) - s.length = k + 1 := by omega
    refine Eq.trans (w389887.w483132 s t hlt) ?_
    exact w506227 t hsub (w389887.w137267 s t hlt)
      (w389887.w061351 s t k)

private theorem w273781 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) {a b : ℕ} (hab : a = b)
    (ha : a ≤ t'.length) (hb : b ≤ t'.length) {W : Scheme.{u}}
    (h1 : (s'.v986445 t').obj (s'.length + b) = (s'.v986445 t').obj (s'.length + a))
    (h2 : (s.v986445 t).obj (s.length + e.idx a) = W)
    (h2' : (s.v986445 t).obj (s.length + e.idx b) = W) :
    eqToHom h1 ≫ w398602 s t s' t' c e a ha ≫ eqToHom h2 =
      w398602 s t s' t' c e b hb ≫ eqToHom h2' := by
  subst hab
  rw [eqToHom_refl, Category.id_comp]

private theorem w486890 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) (h : j < s'.length) :
    w600874 s t s' t' c e j hj =
      eqToHom (w389887.w010241 s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
        eqToHom (w169994 s t s' t' c e j h) := dif_pos h

private theorem w041476 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    (s'.v986445 t').v751272.center j =
      ((s.v986445 t).v751272.center (w003623 s t s' t' c e j)).comap
        (w600874 s t s' t' c e j (le_of_lt hj)) := by
  show (s'.v986445 t').center j =
      ((s.v986445 t).center (w003623 s t s' t' c e j)).comap
        (w600874 s t s' t' c e j (le_of_lt hj))
  by_cases h : j < s'.length
  · have hci : c.idx j < s.length := c.w223315 j h
    have w376995 : w003623 s t s' t' c e j = c.idx j := w142274 s t s' t' c e j h
    have hc : s'.center j = (s.center (c.idx j)).comap (c.map j (le_of_lt h)) :=
      c.w056331 j (by rw [w389887.w390034]; exact h)
    have w934791 : (eqToHom (w389887.w010241 s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
          eqToHom (w389887.w010241 s t (le_of_lt hci)).symm) ≫
          eqToHom (w389887.w010241 s t (le_of_lt hci)) =
        eqToHom (w389887.w010241 s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) :=
      w529292 _ _ _ _
    rw [w486890 s t s' t' c e j (le_of_lt hj) h,
      w091766 (s.v986445 t) w376995
        (eqToHom (w389887.w010241 s' t' (le_of_lt h))) (c.map j (le_of_lt h))
        (w169994 s t s' t' c e j h)
        (w389887.w010241 s t (le_of_lt hci)).symm,
      w389887.w568014 s t hci, ← Scheme.IdealSheafData.comap_comp, w934791,
      w389887.w568014 s' t' h, hc]
    exact (Scheme.IdealSheafData.comap_comp _ _ _).symm
  · have w112245 : s'.length ≤ j := not_lt.1 h
    obtain ⟨i, rfl⟩ : ∃ i, j = s'.length + i := ⟨j - s'.length, by omega⟩
    have w571671 : i < t'.length := by omega
    have w986051 : i ≤ t'.length := le_of_lt w571671
    have hsub : s'.length + i - s'.length = i := by omega
    have hidx : w003623 s t s' t' c e (s'.length + i) = s.length + e.idx i := by
      rw [w487864 s t s' t' c e (s'.length + i) w112245, hsub]
    have w227518 : w600874 s t s' t' c e (s'.length + i) (le_of_lt hj) =
        eqToHom (w853568 s' t' (s'.length + i) w112245) ≫
          w398602 s t s' t' c e (s'.length + i - s'.length)
            (w607118 s' t' (s'.length + i) (le_of_lt hj)) ≫
          eqToHom (w510024 s t s' t' c e (s'.length + i) w112245) :=
      dif_neg (not_lt.2 w112245)
    have hshift := w273781 s t s' t' c e hsub
      (w607118 s' t' (s'.length + i) (le_of_lt hj)) w986051
      (w853568 s' t' (s'.length + i) w112245)
      (w510024 s t s' t' c e (s'.length + i) w112245)
      (congrArg (s.v986445 t).obj hidx.symm)
    have w536100 : w398602 s t s' t' c e i w986051 ≫ (w389887.w609150 s t (e.idx i)).hom =
        (w389887.w609150 s' t' i).hom ≫ e.map i w986051 :=
      w859499 s t s' t' c e i w986051
    have w362383 : t'.center i = (t.center (e.idx i)).comap (e.map i w986051) :=
      e.w056331 i (by rw [w389887.w390034]; exact w571671)
    rw [w227518, hshift,
      w829939 (s.v986445 t) hidx.symm (w398602 s t s' t' c e i w986051)
        (congrArg (s.v986445 t).obj hidx.symm),
      w740952 s t (e.idx i), ← Scheme.IdealSheafData.comap_comp, w536100,
      w740952 s' t' i, w362383]
    exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

private theorem w153926 {Y Z : Scheme.{u}} (g : Y ≅ Z) (J : Z.IdealSheafData)
    (w513829 : J ≠ ⊤) : J.comap g.hom ≠ ⊤ := by
  obtain ⟨x, hx⟩ := w342896 J w513829
  have h1 : (g.inv ≫ g.hom).base x ∈ J.support := by
    rw [g.inv_hom_id]
    simpa using hx
  have h2 : g.hom.base (g.inv.base x) ∈ J.support := by simpa using h1
  exact AlgebraicGeometry.Scheme.IdealSheafData.w768424 (J.comap g.hom)
    (g.inv.base x) (AlgebraicGeometry.Scheme.IdealSheafData.w987728.mpr h2)

private theorem w195590 {Y Z : Scheme.{u}} (h : Y = Z) (J : Z.IdealSheafData)
    (w513829 : J ≠ ⊤) : J.comap (eqToHom h) ≠ ⊤ :=
  w153926 (eqToIso h) J w513829

private theorem w856315 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (j : ℕ)
    (hj : j < s'.length + t'.length) : (s'.v986445 t').v751272.center j ≠ ⊤ := by
  show (s'.v986445 t').center j ≠ ⊤
  rcases lt_trichotomy j s'.length with h | h | h
  · have w713276 : s'.center j ≠ ⊤ :=
      c.w263337 j (by rw [w389887.w390034]; exact h)
    rw [w389887.w568014 s' t' h]
    exact w195590 _ _ w713276
  · subst h
    have ht : 0 < t'.length := by omega
    have h0 : t'.center 0 ≠ ⊤ :=
      e.w263337 0 (by rw [w389887.w390034]; exact ht)
    have h2' : (t'.center 0).comap t'.isoZero.inv ≠ ⊤ :=
      w153926 t'.isoZero.symm (t'.center 0) h0
    rw [w389887.w552463 s' t']
    exact w195590 _ _ h2'
  · have hsub : j - s'.length < t'.length := by omega
    have w713276 : t'.center (j - s'.length) ≠ ⊤ :=
      e.w263337 (j - s'.length) (by rw [w389887.w390034]; exact hsub)
    rw [w389887.w483132 s' t' h]
    exact w195590 _ _ w713276

private theorem w976753 {A A' Z Z' : Scheme.{u}} {p : A' ⟶ A} {q : A' ⟶ Z'}
    {f : A ⟶ Z} {g : Z' ⟶ Z} (h : IsPullback p q f g) (a : ↥A) (b : ↥Z')
    (hab : f.base a = g.base b) : ∃ a' : ↥A', p.base a' = a := by
  obtain ⟨w, hw1, w955487⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback a b hab
  refine ⟨h.isoPullback.inv.base w, ?_⟩
  have h2 : h.isoPullback.hom ≫ pullback.fst f g = p := h.isoPullback_hom_fst
  have key : h.isoPullback.inv ≫ p = pullback.fst f g := by
    calc h.isoPullback.inv ≫ p
        = h.isoPullback.inv ≫ h.isoPullback.hom ≫ pullback.fst f g := by rw [h2]
      _ = pullback.fst f g := by rw [Iso.inv_hom_id_assoc]
  calc p.base (h.isoPullback.inv.base w)
      = (h.isoPullback.inv ≫ p).base w := rfl
    _ = (pullback.fst f g).base w := by rw [key]
    _ = a := hw1

private theorem w581622 {Y : Scheme.{u}} (d : w389887 Y) (i : ℕ)
    (w : ↥(d.v751272.v482225 i)) (hw : w ∈ (d.center i).support) :
    w ∈ (d.v751272.center i).support := by
  rw [w389887.w459070]
  exact hw

private theorem w229002 {Y : Scheme.{u}} (s : w389887 Y)
    (t : w389887 (s.obj s.length))
    (h1 : (s.v986445 t).obj (s.length + 0) = s.obj (s.length + 0))
    (h2 : (s.v986445 t).obj (s.length + 0) = s.obj s.length) :
    eqToHom h1 ≫ s.proj (s.length + 0) = eqToHom h2 ≫ s.proj s.length := rfl

private theorem w135421 {Y : Scheme.{u}} (s : w389887 Y)
    (t : w389887 (s.obj s.length)) (n : ℕ) :
    (s.v986445 t).proj (s.length + n) =
      (w389887.w609150 s t n).hom ≫ t.proj n ≫ s.proj s.length := by
  induction n with
  | zero =>
      have hA : (w389887.w609150 s t 0).hom ≫ t.proj 0 ≫ s.proj s.length =
          eqToHom (w389887.w912814 s t) ≫ s.proj s.length := by
        rw [w597547, w389887.v161519, Category.assoc, Iso.inv_hom_id_assoc]
      exact ((w389887.w047425 s t (le_of_eq (Nat.add_zero s.length))).trans
        (w229002 s t _ _)).trans hA.symm
  | succ n ih =>
      have hs : (s.v986445 t).proj (s.length + (n + 1)) =
          (s.v986445 t).map (s.length + n) ≫ (s.v986445 t).proj (s.length + n) :=
        w389887.w375097 (s.v986445 t) (s.length + n)
      rw [hs, ih, w389887.w671739_assoc, ← Category.assoc (t.map n),
        ← w389887.w375097]

private theorem w486680 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) (i : ℕ)
    (hi : i < s.length + t.length)
    (w779270 : ∀ j : ℕ, j < s'.length + t'.length → w003623 s t s' t' c e j ≠ i)
    (z : ↥((s.v986445 t).v751272.v482225 i)) (hz : z ∈ ((s.v986445 t).v751272.center i).support)
    (x' : ↥X') :
    φ.base x' ≠ ((s.v986445 t).v751272.w011900 i).base z := by
  intro heq
  have w100591 : z ∈ ((s.v986445 t).center i).support := by
    rw [w389887.w459070] at hz
    exact hz
  have w566814 : φ.base x' = ((s.v986445 t).proj i).base z :=
    heq.trans (congrArg (fun m : (s.v986445 t).v751272.v482225 i ⟶ X => m.base z)
      (w389887.w553969 (s.v986445 t) i))
  by_cases hlt : i < s.length
  · have hobj : (s.v986445 t).obj i = s.obj i := w389887.w010241 s t (le_of_lt hlt)
    rw [w389887.w568014 s t hlt] at w100591
    have hzs : (eqToHom hobj).base z ∈ (s.center i).support :=
      Scheme.IdealSheafData.w987728.mp w100591
    have heq2 : φ.base x' = (s.proj i).base ((eqToHom hobj).base z) :=
      (w566814.trans (congrArg (fun m : (s.v986445 t).obj i ⟶ X => m.base z)
          (w389887.w047425 s t (le_of_lt hlt)))).trans rfl
    refine c.omitted i ?_ ?_ ((eqToHom hobj).base z) ?_ x' ?_
    · rw [w389887.w390034]
      exact hlt
    · intro j hj hji
      rw [w389887.w390034] at hj
      exact w779270 j (by omega) ((w142274 s t s' t' c e j hj).trans hji)
    · exact w581622 s i _ hzs
    · exact heq2.trans (congrArg (fun m : s.obj i ⟶ X => m.base ((eqToHom hobj).base z))
        (w389887.w553969 s i)).symm
  · have w112245 : s.length ≤ i := not_lt.1 hlt
    obtain ⟨n, rfl⟩ : ∃ n, i = s.length + n := ⟨i - s.length, by omega⟩
    have hn : n < t.length := by omega
    rw [w740952 s t n] at w100591
    have hzt : ((w389887.w609150 s t n).hom).base z ∈ (t.center n).support :=
      Scheme.IdealSheafData.w987728.mp w100591
    have heq2 : φ.base x' =
        (s.proj s.length).base ((t.proj n).base (((w389887.w609150 s t n).hom).base z)) :=
      (w566814.trans (congrArg (fun m : (s.v986445 t).obj (s.length + n) ⟶ X => m.base z)
          (w135421 s t n))).trans rfl
    have w387345 : (s.v751272.w011900 s.v751272.length).base
        ((t.proj n).base (((w389887.w609150 s t n).hom).base z)) = φ.base x' :=
      (congrArg (fun m : s.obj s.length ⟶ X =>
          m.base ((t.proj n).base (((w389887.w609150 s t n).hom).base z)))
        (w389887.w553969 s s.v751272.length)).trans heq2.symm
    obtain ⟨a', ha'⟩ := w976753 c.w387715
      ((t.proj n).base (((w389887.w609150 s t n).hom).base z)) x' w387345
    refine e.omitted n ?_ ?_ (((w389887.w609150 s t n).hom).base z) ?_ a' ?_
    · rw [w389887.w390034]
      exact hn
    · intro m hm hmn
      rw [w389887.w390034] at hm
      refine w779270 (s'.length + m) (by omega) ?_
      rw [w487864 s t s' t' c e (s'.length + m) (Nat.le_add_right _ _),
        show s'.length + m - s'.length = m by omega, hmn]
    · exact w581622 t n _ hzt
    · exact ha'.trans (congrArg (fun m : t.obj n ⟶ s.obj s.length =>
        m.base (((w389887.w609150 s t n).hom).base z))
        (w389887.w553969 t n)).symm

def v986445 (s : w389887 X) (t : w389887 (s.obj s.length))
    (s' : w389887 X') (t' : w389887 (s'.obj s'.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (e : w648944 c.v387898 t'.v751272 t.v751272) :
    w648944 φ (s'.v986445 t').v751272 (s.v986445 t).v751272 where
  idx := w003623 s t s' t' c e
  map := w600874 s t s' t' c e
  w042116 := w868965 s t s' t' c e
  w385908 := w657438 s t s' t' c e
  w521986 := w585988 s t s' t' c e
  isPullback := w352299 s t s' t' c e
  step := w482541 s t s' t' c e
  w056331 := w041476 s t s' t' c e
  w263337 := w856315 s t s' t' c e
  omitted := w486680 s t s' t' c e

end w366533

end w648944

theorem w543961.w469216 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    {s' : w129261 X'} {s : w129261 X} (h : w543961 φ s' s) :
    Nonempty (w648944 φ s' s) := by
  obtain ⟨idx, e, hlt, hmono, hlen, hsup, hfst, w424931, w362383⟩ := h
  refine ⟨{
    idx := idx
    map := fun j hj => (e j hj).hom ≫ pullback.snd φ (s.w011900 (idx j))
    w042116 := hlen
    w385908 := hlt
    w521986 := fun j hj => hmono j (j + 1) hj (Nat.lt_succ_self j)
    isPullback := ?_
    step := ?_
    w056331 := ?_
    w263337 := ?_
    omitted := ?_ }⟩
  · intro j hj
    have hp : IsPullback ((e j hj).hom ≫ pullback.snd φ (s.w011900 (idx j)))
        ((e j hj).hom ≫ pullback.fst φ (s.w011900 (idx j))) (s.w011900 (idx j)) φ :=
      w648944.w815295 (e j hj)
        (IsPullback.of_hasPullback φ (s.w011900 (idx j))).flip
    rw [hfst j hj] at hp
    exact hp
  · intro j hj
    have hr : idx j ≤ idx (j + 1) := le_of_lt (hmono j (j + 1) hj (Nat.lt_succ_self j))
    have w344415 : (s'.w058096 j ≫ (e j (le_of_lt hj)).hom) ≫
          pullback.snd φ (s.w011900 (idx j)) =
        ((e (j + 1) hj).hom ≫ s.v890150 φ hr) ≫ pullback.snd φ (s.w011900 (idx j)) :=
      congrArg (fun m => m ≫ pullback.snd φ (s.w011900 (idx j))) (w424931 j hj hr)
    calc s'.w058096 j ≫ ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.w011900 (idx j)))
        = (s'.w058096 j ≫ (e j (le_of_lt hj)).hom) ≫
            pullback.snd φ (s.w011900 (idx j)) := (Category.assoc _ _ _).symm
      _ = ((e (j + 1) hj).hom ≫ s.v890150 φ hr) ≫
            pullback.snd φ (s.w011900 (idx j)) := w344415
      _ = (e (j + 1) hj).hom ≫
            (s.v890150 φ hr ≫ pullback.snd φ (s.w011900 (idx j))) := Category.assoc _ _ _
      _ = (e (j + 1) hj).hom ≫
            (pullback.snd φ (s.w011900 (idx (j + 1))) ≫ s.v105279 hr) := by
              rw [w129261.w823853]
      _ = ((e (j + 1) hj).hom ≫ pullback.snd φ (s.w011900 (idx (j + 1)))) ≫
            s.v105279 hr := (Category.assoc _ _ _).symm
  · exact w362383
  · intro j hj htop
    obtain ⟨x, hx⟩ := (hsup (idx j) (hlt j hj)).mpr ⟨j, hj, rfl⟩
    refine AlgebraicGeometry.Scheme.IdealSheafData.w768424 _ x hx ?_
    have h1 : (s.center (idx j)).comap
        ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.w011900 (idx j))) = ⊤ :=
      (w362383 j hj).symm.trans htop
    have h2 : ((s.center (idx j)).comap
          ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.w011900 (idx j)))).comap
          (e j (le_of_lt hj)).inv =
        (⊤ : (s'.v482225 j).IdealSheafData).comap (e j (le_of_lt hj)).inv := by
      rw [h1]
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id_assoc,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_top] at h2
    exact h2
  · intro i hi w779270 z hz x' heq
    obtain ⟨w, _, w503105⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback x' z heq
    have hmem : w ∈ ((s.center i).comap (pullback.snd φ (s.w011900 i))).support := by
      have hw : (pullback.snd φ (s.w011900 i)).base w ∈ (s.center i).support := by
        rw [w503105]
        exact hz
      exact AlgebraicGeometry.Scheme.IdealSheafData.w987728.mpr hw
    obtain ⟨j, hj, hji⟩ := (hsup i hi).mp ⟨w, hmem⟩
    exact w779270 j hj hji

theorem w924570 {k : Type u} [Field k] {X X' : Scheme.{u}} (φ : X' ⟶ X)
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData}
    {p' : X' ⟶ Spec (CommRingCat.of k)} {I' : X'.IdealSheafData} {m' : ℕ}
    {E' : List X'.IdealSheafData}
    (S : w519411 p I m E)
    (T : w519411 (S.proj S.tow389887.length ≫ p) (S.ideal S.tow389887.length) m
      (S.boundary S.tow389887.length))
    (S' : w519411 p' I' m' E')
    (T' : w519411 (S'.proj S'.tow389887.length ≫ p') (S'.ideal S'.tow389887.length)
      m' (S'.boundary S'.tow389887.length))
    (hinv : w863653.{u})
    (c : w648944 φ S'.tow389887.v751272 S.tow389887.v751272)
    (e : w648944 c.v387898 T'.tow389887.v751272 T.tow389887.v751272) :
    w543961 φ (S'.v986445 T' hinv).w134221.tow129261
      (S.v986445 T hinv).w134221.tow129261 := by
  have C : w648944 φ (S'.tow389887.v986445 T'.tow389887).v751272
      (S.tow389887.v986445 T.tow389887).v751272 :=
    w648944.v986445 S.tow389887 T.tow389887 S'.tow389887 T'.tow389887 c e
  have h1 : (S.v986445 T hinv).w134221.tow129261 =
      (S.tow389887.v986445 T.tow389887).v751272 :=
    w519411.w083339 (S.v986445 T hinv)
  have h2 : (S'.v986445 T' hinv).w134221.tow129261 =
      (S'.tow389887.v986445 T'.tow389887).v751272 :=
    w519411.w083339 (S'.v986445 T' hinv)
  rw [h1, h2]
  exact C.w030392

theorem w490613 {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}} (φ : X' ⟶ X)
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData}
    {p' : X' ⟶ Spec (CommRingCat.of k')} {I' : X'.IdealSheafData} {m' : ℕ}
    {E' : List X'.IdealSheafData}
    (S : w519411 p I m E)
    (T : w519411 (S.proj S.tow389887.length ≫ p) (S.ideal S.tow389887.length) m
      (S.boundary S.tow389887.length))
    (S' : w519411 p' I' m' E')
    (T' : w519411 (S'.proj S'.tow389887.length ≫ p') (S'.ideal S'.tow389887.length)
      m' (S'.boundary S'.tow389887.length))
    (hinv : w863653.{u})
    (c : w648944 φ S'.tow389887.v751272 S.tow389887.v751272)
    (e : w648944 c.v387898 T'.tow389887.v751272 T.tow389887.v751272) :
    w543961 φ (S'.v986445 T' hinv).w134221.tow129261
      (S.v986445 T hinv).w134221.tow129261 := by
  have C : w648944 φ (S'.tow389887.v986445 T'.tow389887).v751272
      (S.tow389887.v986445 T.tow389887).v751272 :=
    w648944.v986445 S.tow389887 T.tow389887 S'.tow389887 T'.tow389887 c e
  have h1 : (S.v986445 T hinv).w134221.tow129261 =
      (S.tow389887.v986445 T.tow389887).v751272 :=
    w519411.w083339 (S.v986445 T hinv)
  have h2 : (S'.v986445 T' hinv).w134221.tow129261 =
      (S'.tow389887.v986445 T'.tow389887).v751272 :=
    w519411.w083339 (S'.v986445 T' hinv)
  rw [h1, h2]
  exact C.w030392

end w947660

end
