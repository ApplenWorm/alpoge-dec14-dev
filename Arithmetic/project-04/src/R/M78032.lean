import Mathlib
import R.M92452
import R.M94334
import R.M25534
import R.M61719
import R.M04576
import R.M00782
import R.M88987
import R.M04054
import R.M19847
import R.M99152
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w389887

theorem w947526 {X : Scheme.{u}} (d d' : w389887 X)
    (hlen : d.length = d'.length)
    (e : ∀ i : ℕ, i ≤ d.length → (d.obj i ≅ d'.obj i))
    (w579418 : (e 0 (Nat.zero_le _)).hom ≫ d'.isoZero.hom = d.isoZero.hom)
    (w428092 : ∀ (i : ℕ) (hi : i < d.length),
      (e (i + 1) hi).hom ≫ d'.map i = d.map i ≫ (e i hi.le).hom)
    (w221870 : ∀ (i : ℕ) (hi : i < d.length),
      (d'.center i).comap (e i hi.le).hom = d.center i) :
    d.v751272.v472058 d'.v751272 := by
  refine ⟨?_, fun i hi => e i (hi.trans_eq d.w390034), ?_, ?_, ?_⟩
  · rw [d.w390034, d'.w390034]
    exact hlen
  · rw [d'.w635713, d.w635713]
    exact w579418
  · intro i hi
    rw [d'.w901122, d.w901122]
    exact w428092 i (lt_of_lt_of_eq hi d.w390034)
  · intro i hi
    rw [d'.w459070, d.w459070]
    exact w221870 i (lt_of_lt_of_eq hi d.w390034)

theorem w978116 {X : Scheme.{u}} (s : w129261 X) :
    (w572565 s).v751272.v472058 s := by
  refine ⟨(w390034 (w572565 s)).trans (w196063 s), fun i _ => Iso.refl _, ?_, ?_, ?_⟩
  · have w333658 : (w572565 s).v751272.isoZero = s.isoZero :=
      (w635713 (w572565 s)).trans (w853430 s)
    have hz : (w572565 s).v751272.isoZero.hom = s.isoZero.hom :=
      congrArg (fun e : (w572565 s).v751272.v482225 0 ≅ X => e.hom) w333658
    exact (Category.id_comp s.isoZero.hom).trans hz.symm
  · intro i _
    have hb : (w572565 s).v751272.w058096 i = s.w058096 i :=
      (w901122 (w572565 s) i).trans (w488157 s i)
    exact (Category.id_comp (s.w058096 i)).trans
      ((Category.comp_id ((w572565 s).v751272.w058096 i)).trans hb).symm
  · intro i _
    have hc : (w572565 s).v751272.center i = s.center i :=
      (w459070 (w572565 s) i).trans (w939963 s i)
    rw [hc]
    show (s.center i).comap (𝟙 (s.v482225 i)) = s.center i
    simp

@[reducible]
def empty (X : Scheme.{u}) : w389887 X := w097827 X

@[simp]
theorem w183133 (X : Scheme.{u}) : (empty X).length = 0 :=
  w479147 X

@[simp]
theorem w362444 (X : Scheme.{u}) (i : ℕ) : (empty X).obj i = X :=
  w619526 X i

@[simp]
theorem w891942 (X : Scheme.{u}) : (empty X).isoZero = Iso.refl X :=
  w123852 X

theorem w430808 {X : Scheme.{u}} (s : w389887 X)
    (t : w389887 (s.obj s.length)) {j : ℕ} (h : j = s.length) :
    (s.v986445 t).obj j = s.obj s.length := by
  subst h
  exact w010241 s t le_rfl

theorem w617938 {X : Scheme.{u}} (s : w389887 X)
    (t : w389887 (s.obj s.length)) {i j : ℕ} (hi : 0 < i) (h : j = s.length + i) :
    (s.v986445 t).obj j = t.obj i := by
  have h2 : j - s.length = i := by omega
  rw [w137267 s t (by omega), h2]

def w378018 {X : Scheme.{u}} (s : w389887 X) (t : w389887 (s.obj s.length))
    (i j : ℕ) (h : j = s.length + i) : (s.v986445 t).obj j ≅ t.obj i :=
  if hi : 0 < i then eqToIso (w617938 s t hi h)
  else
    eqToIso (w430808 s t (by omega)) ≪≫ t.isoZero.symm ≪≫
      eqToIso (congrArg (fun n => t.obj n) (show (0 : ℕ) = i by omega))

theorem w780693 {X : Scheme.{u}} (s : w389887 X)
    (t : w389887 (s.obj s.length)) :
    (s.w378018 t 0 s.length (Nat.add_zero s.length).symm).hom ≫ t.isoZero.hom =
      eqToHom (w430808 s t rfl) := by
  unfold w378018
  rw [dif_neg (Nat.lt_irrefl 0)]
  simp

private theorem w175748 {X : Scheme.{u}} (s : w389887 X)
    (t : w389887 (s.obj s.length)) (i j : ℕ) (hi : 0 < i) (h : j = s.length + i) :
    (s.w378018 t i j h).hom = eqToHom (w617938 s t hi h) := by
  unfold w378018
  rw [dif_pos hi, eqToIso.hom]

private theorem w672192 {X : Scheme.{u}} (s : w389887 X)
    (t : w389887 (s.obj s.length)) (i j : ℕ) (h : j + 1 = s.length + (i + 1)) :
    (s.w378018 t (i + 1) (j + 1) h).hom =
      eqToHom (w617938 s t (Nat.succ_pos i) h) :=
  w175748 s t (i + 1) (j + 1) (Nat.succ_pos i) h

private theorem w104847 {X : Scheme.{u}} (s : w389887 X)
    (t : w389887 (s.obj s.length)) (j : ℕ) (h : j = s.length + 0) :
    (s.w378018 t 0 j h).hom =
      eqToHom (w430808 s t (show j = s.length by omega)) ≫ t.isoZero.inv := by
  unfold w378018
  rw [dif_neg (Nat.lt_irrefl 0)]
  simp

private theorem w027467 {Y : Scheme.{u}} (d : w389887 Y) {a b : ℕ}
    (hab : a = b) :
    d.map a = eqToHom (congrArg d.obj (congrArg (fun n => n + 1) hab)) ≫ d.map b ≫
      eqToHom (congrArg d.obj hab.symm) := by
  subst hab
  simp

theorem w836991 {X : Scheme.{u}} (s : w389887 X)
    (t : w389887 (s.obj s.length)) (i j : ℕ) (h : j = s.length + i) :
    (s.v986445 t).map j ≫ (s.w378018 t i j h).hom =
      (s.w378018 t (i + 1) (j + 1) (by omega)).hom ≫ t.map i := by
  by_cases hi : 0 < i
  · have hgt : s.length < j := by omega
    rw [w175748 s                  t i j hi h,
      w672192 s t i                j (by omega),
      w971771 s t hgt,
      w027467 t (show j -          s.length = i by omega)]
    simp
  · have w802658 : i = 0 := by omega
    subst w802658
    have hj : j = s.length :=   by omega
    subst hj
    rw [w104847                 s t s.length h,
      w672192                   s t 0 s.length (by omega),
      w078445 s                 t]
    simp

private theorem w506227 {Z Y : Scheme.{u}} (t : w389887 Z)
    {a b : ℕ} (e : a = b) (h1 : Y = t.obj a) (h2 : Y = t.obj b) :
    (t.center a).comap (eqToHom h1) = (t.center b).comap (eqToIso h2).hom := by
  subst e
  rfl

private theorem w693013 {A B C : Scheme.{u}} (e : A = B)
    (f : B ⟶ C) (I : C.IdealSheafData) (e' : A = B) :
    (I.comap f).comap (eqToHom e') = I.comap (eqToHom e ≫ f) := by
  subst e
  simp

theorem w556209 {X : Scheme.{u}} (s : w389887 X)
    (t : w389887 (s.obj s.length)) (i j : ℕ) (h : j = s.length + i) :
    (s.v986445 t).center j = (t.center i).comap (s.w378018 t i j h).hom := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    obtain rfl : j = s.length := by omega
    have hiso : (s.w378018 t 0 s.length h).hom =
        eqToHom (w430808 s t rfl) ≫ t.isoZero.inv := by
      unfold w378018
      rw [dif_neg (Nat.lt_irrefl 0)]
      simp
    rw [w552463, hiso]
    exact w693013 _ _ _ _
  · have hj : s.length < j := by omega
    have hiso : s.w378018 t       i j h = eqToIso (w617938 s t hi h) := by
      unfold w378018
      exact dif_pos hi
    rw [w483132 s t hj, hiso]
    exact w506227                 t (show j - s.length = i by omega) _ _

def w758760 {X' X : Scheme.{u}} (d' : w389887 X') (d : w389887 X)
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i)) (i : ℕ)
    (hi : i ≤ d'.v751272.length) : d'.v751272.v482225 i ⟶ d.v751272.v482225 i :=
  eqToHom (w482395 d' i) ≫ c i (hi.trans_eq (w390034 d')) ≫
    eqToHom (w482395 d i).symm

private theorem w718312 {X' X : Scheme.{u}} {d' : w389887 X'} {d : w389887 X}
    (hlen : d'.length = d.length) : d'.v751272.length = d.v751272.length := by
  rw [w390034, w390034]
  exact hlen

private theorem w736783 {X' X : Scheme.{u}} {g : X' ⟶ X} {d' : w389887 X'}
    {d : w389887 X} (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (w579418 : c 0 (Nat.zero_le _) ≫ d.isoZero.hom = d'.isoZero.hom ≫ g) :
    w758760 d' d c 0 (Nat.zero_le _) ≫ d.v751272.isoZero.hom = d'.v751272.isoZero.hom ≫ g := by
  have hp : w758760 d' d c 0 (Nat.zero_le _) = c 0 (Nat.zero_le _) :=
    (Category.id_comp (c 0 (Nat.zero_le _) ≫ 𝟙 (d.obj 0))).trans (Category.comp_id _)
  have hz : d.v751272.isoZero.hom = d.isoZero.hom :=
    congrArg (fun e : d.v751272.v482225 0 ≅ X => e.hom) (w635713 d)
  have hz' : d'.v751272.isoZero.hom = d'.isoZero.hom :=
    congrArg (fun e : d'.v751272.v482225 0 ≅ X' => e.hom) (w635713 d')
  rw [hp, hz, hz']
  exact w579418

private theorem w528401 {X' X : Scheme.{u}} {d' : w389887 X'} {d : w389887 X}
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hpb : ∀ (i : ℕ) (hi : i < d'.length),
      IsPullback (c (i + 1) hi) (d'.map i) (d.map i) (c i hi.le))
    (i : ℕ) (hi : i < d'.v751272.length) :
    IsPullback (w758760 d' d c (i + 1) hi) (d'.v751272.w058096 i) (d.v751272.w058096 i)
      (w758760 d' d c i hi.le) := by
  have hi' : i < d'.length := hi.trans_eq (w390034 d')
  have h1 : w758760 d' d c (i + 1) hi = c (i + 1) hi' := by
    show 𝟙 (d'.obj (i + 1)) ≫ c (i + 1) hi' ≫ 𝟙 (d.obj (i + 1)) = c (i + 1) hi'
    rw [Category.id_comp, Category.comp_id]
  have h2 : w758760 d' d c i hi.le = c i hi'.le := by
    show 𝟙 (d'.obj i) ≫ c i hi'.le ≫ 𝟙 (d.obj i) = c i hi'.le
    rw [Category.id_comp, Category.comp_id]
  rw [h1, h2, w901122, w901122]
  exact hpb i hi'

private theorem w343433 {A A' B B' : Scheme.{u}} (e1 : A = A') (e2 : B = B')
    (f : A' ⟶ B') (I : B.IdealSheafData) (I' : B'.IdealSheafData)
    (J : A.IdealSheafData) (J' : A'.IdealSheafData)
    (hI : HEq I I') (w513829 : HEq J J') (h : J' = I'.comap f) :
    J = I.comap (eqToHom e1 ≫ f ≫ eqToHom e2.symm) := by
  subst e1
  subst e2
  have hI2 : I = I' := eq_of_heq hI
  have hJ2 : J = J' := eq_of_heq w513829
  rw [hI2, hJ2, h]
  simp

private theorem w354248 {X' X : Scheme.{u}} {d' : w389887 X'} {d : w389887 X}
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hc : ∀ (i : ℕ) (hi : i < d'.length), d'.center i = (d.center i).comap (c i hi.le))
    (i : ℕ) (hi : i < d'.v751272.length) :
    d'.v751272.center i = (d.v751272.center i).comap (w758760 d' d c i hi.le) := by
  have h1 : i < d'.length := lt_of_lt_of_eq hi (w390034 d')
  have key := w343433 (w482395 d' i) (w482395 d i) (c i h1.le)
    (d.v751272.center i) (d.center i) (d'.v751272.center i) (d'.center i)
    (heq_of_eq (w459070 d i)) (heq_of_eq (w459070 d' i)) (hc i h1)
  exact key

def w071544 {X' X : Scheme.{u}} (g : X' ⟶ X) (d' : w389887 X')
    (d : w389887 X) (hlen : d'.length = d.length)
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (w579418 : c 0 (Nat.zero_le _) ≫ d.isoZero.hom = d'.isoZero.hom ≫ g)
    (hpb : ∀ (i : ℕ) (hi : i < d'.length),
      IsPullback (c (i + 1) hi) (d'.map i) (d.map i) (c i hi.le))
    (hc : ∀ (i : ℕ) (hi : i < d'.length), d'.center i = (d.center i).comap (c i hi.le)) :
    w462905 g d'.v751272 d.v751272 where
  comp := w758760 d' d c
  comp_zero := w736783 c w579418
  pullback := w528401 c hpb
  length_eq := w718312 hlen
  center_eq := w354248 c hc

end w389887

namespace w462905

def v387898 {X' X : Scheme.{u}} {g : X' ⟶ X} {t : w129261 X'} {s : w129261 X}
    (D : w462905 g t s) : t.v482225 t.length ⟶ s.v482225 s.length :=
  D.comp t.length le_rfl ≫ eqToHom (congrArg (fun n => s.v482225 n) D.length_eq)

theorem w927902 {X' X : Scheme.{u}} {g : X' ⟶ X} {t : w129261 X'} {s : w129261 X}
    (D : w462905 g t s) :
    D.v387898 = D.comp t.length le_rfl ≫ eqToHom (congrArg (fun n => s.v482225 n) D.length_eq) :=
  rfl

end w462905

namespace w389887

def w730914 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : w389887 X)
    (t : w389887 (s.obj s.length)) (s' : w389887 X')
    (t' : w389887 (s'.obj s'.length))
    (D : w462905 g s'.v751272 s.v751272)
    (D' : w462905 D.v387898 t'.v751272 t.v751272)
    (i : ℕ) (hi : i ≤ (s'.v986445 t').length) :
    (s'.v986445 t').obj i ⟶ (s.v986445 t).obj i :=
  have hlen : s'.length = s.length :=
    (w390034 s').symm.trans (D.length_eq.trans (w390034 s))
  have w264240 : i ≤ s'.length + t'.length := hi
  if h : i ≤ s'.length then
    eqToHom (w010241 s' t' h) ≫ eqToHom (w482395 s' i).symm ≫
      D.comp i (h.trans_eq (w390034 s').symm) ≫ eqToHom (w482395 s i) ≫
        eqToHom (w010241 s t (show i ≤ s.length by omega)).symm
  else
    (s'.w378018 t' (i - s'.length) i (by omega)).hom ≫
      eqToHom (w482395 t' (i - s'.length)).symm ≫
        D'.comp (i - s'.length)
            ((show i - s'.length ≤ t'.length by omega).trans_eq (w390034 t').symm) ≫
          eqToHom (w482395 t (i - s'.length)) ≫
            (s.w378018 t (i - s'.length) i (by omega)).inv

theorem w434070 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : w389887 X)
    (t : w389887 (s.obj s.length)) (s' : w389887 X')
    (t' : w389887 (s'.obj s'.length))
    (D : w462905 g s'.v751272 s.v751272)
    (D' : w462905 D.v387898 t'.v751272 t.v751272) :
    (s'.v986445 t').length = (s.v986445 t).length := by
  have h1 : s'.length = s.length :=
    (w390034 s').symm.trans (D.length_eq.trans (w390034 s))
  have h2 : t'.length = t.length :=
    (w390034 t').symm.trans (D'.length_eq.trans (w390034 t))
  show s'.length + t'.length = s.length + t.length
  omega

private theorem w753028 {P Q Q' R R' S X' X : Scheme.{u}}
    (a₁ : P = Q) (a₂ : Q = Q') (a₃ : R' = R) (a₄ : R = S) (a₅ : S = R)
    (u : Q' ⟶ R') (w855640 : R ⟶ X) (w601361 : R' ⟶ X) (w168038 : Q ⟶ X') (w302407 : Q' ⟶ X')
    (g : X' ⟶ X) (h1 : HEq w601361 w855640) (h2 : HEq w302407 w168038)
    (key : u ≫ w601361 = w302407 ≫ g) :
    (eqToHom a₁ ≫ eqToHom a₂ ≫ u ≫ eqToHom a₃ ≫ eqToHom a₄) ≫ eqToHom a₅ ≫ w855640 =
      (eqToHom a₁ ≫ w168038) ≫ g := by
  subst a₄
  subst a₃
  subst a₂
  subst a₁
  have e1 : w601361 = w855640 := eq_of_heq h1
  have e2 : w302407 = w168038 := eq_of_heq h2
  subst e1
  subst e2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact key

private theorem w225864 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : w389887 X)
    (t : w389887 (s.obj s.length)) (s' : w389887 X')
    (t' : w389887 (s'.obj s'.length))
    (D : w462905 g s'.v751272 s.v751272)
    (D' : w462905 D.v387898 t'.v751272 t.v751272) :
    w730914 g s t s' t' D D' 0 (Nat.zero_le _) ≫ (s.v986445 t).isoZero.hom =
      (s'.v986445 t').isoZero.hom ≫ g := by
  rw [w282334 s t, w282334 s' t']
  refine w753028 (w010241 s' t' (Nat.zero_le _))
    (w482395 s' 0).symm (w482395 s 0) (w010241 s t (Nat.zero_le _)).symm
    (w787480 s t) (D.comp 0 (Nat.zero_le _)) s.isoZero.hom s.v751272.isoZero.hom
    s'.isoZero.hom s'.v751272.isoZero.hom g ?_ ?_ D.comp_zero
  · exact heq_of_eq (congrArg (fun e : s.v751272.v482225 0 ≅ X => e.hom) (w635713 s))
  · exact heq_of_eq (congrArg (fun e : s'.v751272.v482225 0 ≅ X' => e.hom) (w635713 s'))

private theorem w809790 {w563048 w786757 w192082 w920358 w497977 w698149 w461455 w048350 : Scheme.{u}}
    {fst : w563048 ⟶ w786757} {snd : w563048 ⟶ w192082} {f : w786757 ⟶ w920358} {gg : w192082 ⟶ w920358}
    (h : IsPullback fst snd f gg)
    (w188036 : w563048 ≅ w497977) (eA : w786757 ≅ w698149) (eB : w192082 ≅ w461455) (w164545 : w920358 ≅ w048350)
    {w805198 : w497977 ⟶ w698149} {w604218 : w497977 ⟶ w461455} {f' : w698149 ⟶ w048350} {w307474 : w461455 ⟶ w048350}
    (h1 : w805198 = w188036.inv ≫ fst ≫ eA.hom) (h2 : w604218 = w188036.inv ≫ snd ≫ eB.hom)
    (h3 : f' = eA.inv ≫ f ≫ w164545.hom) (h4 : w307474 = eB.inv ≫ gg ≫ w164545.hom) :
    IsPullback w805198 w604218 f' w307474 := by
  subst h1
  subst h2
  subst h3
  subst h4
  refine h.of_iso w188036 eA eB w164545 ?_ ?_ ?_ ?_ <;> simp

private theorem w874789 {w563048 w786757 w192082 w920358 w497977 w698149 w461455 w048350 : Scheme.{u}}
    {fst : w563048 ⟶ w786757} {snd : w563048 ⟶ w192082} {f : w786757 ⟶ w920358} {gg : w192082 ⟶ w920358}
    (h : IsPullback fst snd f gg)
    (f670928 : w497977 = w563048) (ex : w786757 = w698149) (w445233 : w192082 = w461455) (w337609 : w920358 = w048350)
    {w805198 : w497977 ⟶ w698149} {w604218 : w497977 ⟶ w461455} {f' : w698149 ⟶ w048350} {w307474 : w461455 ⟶ w048350}
    (h1 : w805198 = eqToHom f670928 ≫ fst ≫ eqToHom ex)
    (h2 : w604218 = eqToHom f670928 ≫ snd ≫ eqToHom w445233)
    (h3 : f' = eqToHom ex.symm ≫ f ≫ eqToHom w337609)
    (h4 : w307474 = eqToHom w445233.symm ≫ gg ≫ eqToHom w337609) :
    IsPullback w805198 w604218 f' w307474 := by
  subst f670928
  subst ex
  subst w445233
  subst w337609
  subst h1
  subst h2
  subst h3
  subst h4
  simpa using h

private theorem w895549 {w563048 w786757 w192082 w920358 w497977 w698149 w461455 w048350 : Scheme.{u}}
    {fst : w563048 ⟶ w786757} {snd : w563048 ⟶ w192082} {f : w786757 ⟶ w920358} {gg : w192082 ⟶ w920358}
    (h : IsPullback fst snd f gg)
    (f670928 : w497977 = w563048) (ex : w786757 = w698149) (w445233 : w192082 ≅ w461455) (w337609 : w920358 ≅ w048350)
    {w805198 : w497977 ⟶ w698149} {w604218 : w497977 ⟶ w461455} {f' : w698149 ⟶ w048350} {w307474 : w461455 ⟶ w048350}
    (h1 : w805198 = eqToHom f670928 ≫ fst ≫ eqToHom ex)
    (h2 : w604218 = eqToHom f670928 ≫ snd ≫ w445233.hom)
    (h3 : f' = eqToHom ex.symm ≫ f ≫ w337609.hom)
    (h4 : w307474 = w445233.inv ≫ gg ≫ w337609.hom) :
    IsPullback w805198 w604218 f' w307474 := by
  subst f670928
  subst ex
  subst h1
  subst h2
  subst h3
  subst h4
  refine w809790 h (Iso.refl _) (Iso.refl _) w445233 w337609 ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

private theorem w309437 {A B w588463 w127308 w678882 w313489 C w387423 : Scheme.{u}} (f : w588463 ⟶ w678882)
    (a1 : A = B) (a2 : B = w127308) (e1 : w127308 = w588463) (e2 : w678882 = w313489) (w747348 : w313489 = C) (w583709 : C = w387423)
    (c1 : A = w588463) (c2 : w678882 = w387423) :
    eqToHom a1 ≫ eqToHom a2 ≫ (eqToHom e1 ≫ f ≫ eqToHom e2) ≫ eqToHom w747348 ≫ eqToHom w583709
      = eqToHom c1 ≫ f ≫ eqToHom c2 := by
  subst a1
  subst a2
  subst e1
  subst e2
  subst w747348
  subst w583709
  simp

private theorem w403027 {P Q w588463 w678882 S1 w649985 : Scheme.{u}}
    (tm : w588463 ⟶ w678882) (w617143 : S1 ≅ w588463) (w020316 : w649985 ≅ w678882) (u : S1 ⟶ w649985)
    (hz : u ≫ w020316.hom = w617143.hom ≫ tm)
    (c1 : w588463 = P) (c2 : w678882 = Q) (lhs : P ⟶ Q)
    (hl : lhs = eqToHom c1.symm ≫ tm ≫ eqToHom c2) :
    lhs = (w617143 ≪≫ eqToIso c1).inv ≫ u ≫ (w020316 ≪≫ eqToIso c2).hom := by
  subst c1
  subst c2
  subst hl
  simp only [Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rw [hz]
  simp

private theorem w258375 {Y' Y : Scheme.{u}} {gg : Y' ⟶ Y} {d' : w389887 Y'}
    {d : w389887 Y} (E : w462905 gg d'.v751272 d.v751272) (i : ℕ)
    (hi : i < d'.v751272.length) (h1 : i + 1 ≤ d'.v751272.length) (h2 : i ≤ d'.v751272.length) :
    IsPullback ((E.comp (i + 1) h1 : d'.obj (i + 1) ⟶ d.obj (i + 1))) (d'.map i) (d.map i)
      ((E.comp i h2 : d'.obj i ⟶ d.obj i)) := by
  rw [← w901122 d' i, ← w901122 d i]
  exact E.pullback i hi

private theorem w684629 {Y' Y : Scheme.{u}} {gg : Y' ⟶ Y} {d' : w389887 Y'}
    {d : w389887 Y} (E : w462905 gg d'.v751272 d.v751272)
    (hi : 0 < d'.v751272.length) (h1 : 1 ≤ d'.v751272.length) (h2 : 0 ≤ d'.v751272.length) :
    IsPullback ((E.comp 1 h1 : d'.obj 1 ⟶ d.obj 1)) (d'.map 0) (d.map 0)
      ((E.comp 0 h2 : d'.obj 0 ⟶ d.obj 0)) :=
  w258375 E 0 hi h1 h2

private theorem w661834 {Y : Scheme.{u}} (d : w389887 Y) {a b : ℕ} (hab : a = b)
    {A B : Scheme.{u}} (e1 : A = d.obj (a + 1)) (e2 : d.obj a = B)
    (f1 : A = d.obj (b + 1)) (f2 : d.obj b = B) :
    eqToHom e1 ≫ d.map a ≫ eqToHom e2 = eqToHom f1 ≫ d.map b ≫ eqToHom f2 := by
  subst hab
  rfl

private theorem w275499 {X' X : Scheme.{u}} {g : X' ⟶ X} {u : w129261 X'}
    {v : w129261 X} (D : w462905 g u v) {a b : ℕ} (hab : a = b)
    (ha : a ≤ u.length) (hb : b ≤ u.length)
    {A A2 w643057 B : Scheme.{u}} (e1 : A = A2) (e2 : A2 = u.v482225 a) (w694113 : v.v482225 a = w643057) (w033666 : w643057 = B)
    (f1 : A = u.v482225 b) (f2 : v.v482225 b = B) :
    eqToHom e1 ≫ eqToHom e2 ≫ D.comp a ha ≫ eqToHom w694113 ≫ eqToHom w033666
      = eqToHom f1 ≫ D.comp b hb ≫ eqToHom f2 := by
  subst hab
  subst e1
  subst e2
  subst w694113
  subst w033666
  simp

private theorem w197581 {X : Scheme.{u}} (s : w389887 X)
    (t : w389887 (s.obj s.length)) (i j : ℕ) (hi : 0 < i) (h : j = s.length + i) :
    (s.w378018 t i j h).inv = eqToHom (w617938 s t hi h).symm := by
  unfold w378018
  rw [dif_pos hi, eqToIso.inv]

private theorem w940345 {X : Scheme.{u}} (s : w389887 X)
    (t : w389887 (s.obj s.length)) (j : ℕ) (hj : j = s.length)
    (f1 : (s.v986445 t).obj (j + 1) = t.obj 1) (f2 : s.obj s.length = (s.v986445 t).obj j) :
    (s.v986445 t).map j = eqToHom f1 ≫ t.map 0 ≫ t.isoZero.hom ≫ eqToHom f2 := by
  subst hj
  exact w078445 s t

private theorem w874152 {A B C : Scheme.{u}} {u : A ⟶ B} {p p' : B ⟶ C}
    {q q' : A ⟶ C} (h : u ≫ p = q) (hp : p = p') (hq : q = q') : u ≫ p' = q' := by
  subst hp
  subst hq
  exact h

private theorem w391635 {X' X : Scheme.{u}} {g : X' ⟶ X} {u : w129261 X'}
    {v : w129261 X} (D : w462905 g u v) (a : ℕ) (ha : a ≤ u.length)
    (h : a = u.length) :
    D.comp a ha = eqToHom (congrArg u.v482225 h) ≫ D.v387898 ≫
      eqToHom (congrArg v.v482225 (h.trans D.length_eq)).symm := by
  subst h
  rw [w462905.w927902]
  simp

private theorem w851155 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : w389887 X)
    (t : w389887 (s.obj s.length)) (s' : w389887 X')
    (t' : w389887 (s'.obj s'.length))
    (D : w462905 g s'.v751272 s.v751272)
    (D' : w462905 D.v387898 t'.v751272 t.v751272)
    (i : ℕ) (hi : i ≤ (s'.v986445 t').length) (h : i ≤ s'.length) (h2 : i ≤ s.length)
    (h3 : i ≤ s'.v751272.length) :
    w730914 g s t s' t' D D' i hi =
      eqToHom (w010241 s' t' h) ≫ eqToHom (w482395 s' i).symm ≫
        D.comp i h3 ≫ eqToHom (w482395 s i) ≫ eqToHom (w010241 s t h2).symm := by
  unfold w730914
  exact dif_pos h

private theorem w449954 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : w389887 X)
    (t : w389887 (s.obj s.length)) (s' : w389887 X')
    (t' : w389887 (s'.obj s'.length))
    (D : w462905 g s'.v751272 s.v751272)
    (D' : w462905 D.v387898 t'.v751272 t.v751272)
    (i a : ℕ) (hi : i ≤ (s'.v986445 t').length) (h : ¬ i ≤ s'.length)
    (ha : i - s'.length = a) (w289013 : i = s'.length + a) (pf2 : a ≤ t'.v751272.length)
    (w925960 : i = s.length + a) :
    w730914 g s t s' t' D D' i hi =
      (s'.w378018 t' a i w289013).hom ≫ eqToHom (w482395 t' a).symm ≫
        D'.comp a pf2 ≫ eqToHom (w482395 t a) ≫ (s.w378018 t a i w925960).inv := by
  subst ha
  unfold w730914
  exact dif_neg h

private theorem w675208 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : w389887 X)
    (t : w389887 (s.obj s.length)) (s' : w389887 X')
    (t' : w389887 (s'.obj s'.length))
    (D : w462905 g s'.v751272 s.v751272)
    (D' : w462905 D.v387898 t'.v751272 t.v751272)
    (i : ℕ) (hi : i < (s'.v986445 t').length) :
    IsPullback (w730914 g s t s' t' D D' (i + 1) hi) ((s'.v986445 t').map i)
      ((s.v986445 t).map i) (w730914 g s t s' t' D D' i hi.le) := by
  have hlen : s'.length = s.length :=
    (w390034 s').symm.trans (D.length_eq.trans (w390034 s))
  have w369614 : t'.length = t.length :=
    (w390034 t').symm.trans (D'.length_eq.trans (w390034 t))
  have w721173 : s'.v751272.length = s'.length := w390034 s'
  have w326185 : t'.v751272.length = t'.length := w390034 t'
  have hlt : i < s'.length + t'.length := hi
  rcases lt_trichotomy i s'.length with hc | hc | hc
  · have hiS : i < s.length := by omega
    have w174121 : i + 1 ≤ s'.length := hc
    have w114611 : i + 1 ≤ s.length := by omega
    have w614514 : i ≤ s'.length := hc.le
    have w933193 : i ≤ s.length := by omega
    have w864847 : i + 1 ≤ s'.v751272.length := by omega
    have w327774 : i ≤ s'.v751272.length := by omega
    have hlt' : i < s'.v751272.length := by omega
    have hpb := w258375            D i hlt' w864847 w327774
    refine w874789                 hpb (w010241 s' t' w174121)
      (w010241 s t w114611).symm   (w010241 s' t' w614514).symm
      (w010241 s t w933193).symm   ?_ ?_ ?_ ?_
    · rw [w851155 g s t s'         t' D D' (i + 1) hi w174121 w114611 w864847]
      exact w275499 D (rfl         : i + 1 = i + 1) w864847 w864847 _ _ _ _ _ _
    · exact w048433 s' t' hc
    · exact w048433 s t hiS
    · rw [w851155 g s t s'         t' D D' i hi.le w614514 w933193 w327774]
      exact w275499 D (rfl         : i = i) w327774 w327774 _ _ _ _ _ _
  · have w846707 : 0 < t'.length := by omega
    have w974735 : ¬ (i + 1 ≤ s'.length) := by omega
    have w350689 : i + 1 - s'.length = 1 := by omega
    have w012166 : i + 1 = s'.length + 1 := by omega
    have w631486 : i + 1 = s.length + 1 := by omega
    have w001084 : (1 : ℕ) ≤ t'.v751272.length := by omega
    have w783849 : (0 : ℕ) ≤ t'.v751272.length := Nat.zero_le _
    have w945813 : (0 : ℕ) < t'.v751272.length := by omega
    have w128540 : i ≤ s'.v751272.length := by omega
    have w825604 : i ≤ s.length := by   omega
    have hpb := w684629                 D' w945813 w001084 w783849
    have w285409 : t.v751272.isoZero.hom = t.isoZero.hom :=
      congrArg (fun e : t.v751272.v482225 0 ≅ s.obj s.length => e.hom) (w635713 t)
    have w297477 : t'.v751272.isoZero.hom = t'.isoZero.hom :=
      congrArg (fun e : t'.v751272.v482225 0 ≅ s'.obj s'.length => e.hom) (w635713 t')
    have hz : D'.comp 0 w783849 ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.v387898 :=
      w874152 D'.comp_zero              w285409 (congrArg (fun x => x ≫ D.v387898) w297477)
    have hcomp : D.comp i w128540
        = eqToHom (congrArg s'.v751272.v482225 (hc.trans w721173.symm)) ≫ D.v387898 ≫
          eqToHom (congrArg s.v751272.v482225 ((hc.trans w721173.symm).trans D.length_eq)).symm :=
      w391635 D i w128540               (hc.trans w721173.symm)
    refine w895549                      hpb
      (w617938 s' t' Nat.one_pos        w012166)
      (w617938 s t Nat.one_pos          w631486).symm
      (t'.isoZero ≪≫ eqToIso (w430808   s' t' hc).symm)
      (t.isoZero ≪≫ eqToIso (w430808    s t (hc.trans hlen)).symm) ?_ ?_ ?_ ?_
    · rw [w449954 g s t                 s' t' D D' (i + 1) 1 hi w974735 w350689 w012166 w001084 w631486,
        w175748 s'                      t' 1 (i + 1) Nat.one_pos w012166,
        w197581 s                       t 1 (i + 1) Nat.one_pos w631486]
      exact w275499 D' (rfl             : (1 : ℕ) = 1) w001084 w001084 _ _ _ _ _ _
    · rw [Iso.trans_hom, eqToIso.hom]
      exact w940345 s'                  t' i hc _ _
    · rw [Iso.trans_hom, eqToIso.hom]
      exact w940345 s                   t i (hc.trans hlen) _ _
    · have hl : w730914 g s t s'        t' D D' i hi.le =
          eqToHom (w430808              s' t' hc) ≫ D.v387898 ≫
            eqToHom (w430808            s t (hc.trans hlen)).symm := by
        rw [w851155 g s t s'            t' D D' i hi.le hc.le w825604 w128540, hcomp]
        exact w309437 D.v387898         _ _ _ _ _ _ _ _
      exact w403027 D.v387898           t'.isoZero t.isoZero (D'.comp 0 w783849) hz
        (w430808 s' t'                  hc).symm (w430808 s t (hc.trans hlen)).symm _ hl
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, i = s'.length + (a + 1) := ⟨i - s'.length - 1, by omega⟩
    have w602823 : s'.length < s'.length + (a + 1) := by omega
    have w378538 : s.length < s'.length + (a + 1) := by omega
    have w713276 : ¬ (s'.length + (a + 1) ≤ s'.length) := by omega
    have hne1 : ¬ (s'.length + (a + 1) + 1 ≤ s'.length) := by omega
    have hA : s'.length + (a + 1) - s'.length = a + 1 := by omega
    have hA2 : s'.length + (a + 1) + 1 - s'.length = a + 1 + 1 := by omega
    have hB : s'.length + (a + 1) - s.length = a + 1 := by omega
    have w972599 : s'.length + (a + 1) = s'.length + (a + 1) := rfl
    have w832465 : s'.length + (a + 1) + 1 = s'.length + (a + 1 + 1) := by omega
    have w235360 : s'.length + (a + 1) = s.length + (a + 1) := by omega
    have w835625 : s'.length + (a + 1) + 1 = s.length + (a + 1 + 1) := by omega
    have pfT : a + 1 ≤ t'.v751272.length := by omega
    have w684252 : a + 1 + 1 ≤ t'.v751272.length := by omega
    have halt : a + 1 < t'.v751272.length := by omega
    have hpb := w258375 D' (a + 1) halt w684252 pfT
    refine w874789 hpb
      (w617938 s' t' (Nat.succ_pos (a + 1)) w832465)
      (w617938 s t (Nat.succ_pos (a + 1)) w835625).symm
      (w617938 s' t' (Nat.succ_pos a) w972599).symm
      (w617938 s t (Nat.succ_pos a) w235360).symm ?_ ?_ ?_ ?_
    · rw [w449954 g s t s' t' D D' (s'.length + (a + 1) + 1) (a + 1 + 1) hi hne1
          hA2 w832465 w684252 w835625,
        w175748 s' t' (a + 1 + 1) (s'.length + (a + 1) + 1)
          (Nat.succ_pos (a + 1)) w832465,
        w197581 s t (a + 1 + 1) (s'.length + (a + 1) + 1)
          (Nat.succ_pos (a + 1)) w835625]
      exact w275499 D' (rfl : a + 1 + 1 = a + 1 + 1) w684252 w684252 _ _ _ _ _ _
    · rw [w971771 s' t' w602823]
      exact w661834 t' hA _ _ _ _
    · rw [w971771 s t w378538]
      exact w661834 t hB _ _ _ _
    · rw [w449954 g s t s' t' D D' (s'.length + (a + 1)) (a + 1) hi.le w713276 hA w972599
          pfT w235360,
        w175748 s' t' (a + 1) (s'.length + (a + 1)) (Nat.succ_pos a) w972599,
        w197581 s t (a + 1) (s'.length + (a + 1)) (Nat.succ_pos a) w235360]
      exact w275499 D' (rfl : a + 1 = a + 1) pfT pfT _ _ _ _ _ _

private theorem w028242 {A A₁ A₂ B₂ B₁ B : Scheme.{u}}
    (a1 : A = A₁) (a2 : A₁ = A₂) (w747348 : B₂ = B₁) (w583709 : B₁ = B)
    (a : A = A₂) (b : B₂ = B) (c : A₂ ⟶ B₂) :
    eqToHom a1 ≫ eqToHom a2 ≫ c ≫ eqToHom w747348 ≫ eqToHom w583709 =
      eqToHom a ≫ c ≫ eqToHom b := by
  subst a1
  subst a2
  subst w747348
  subst w583709
  simp

private theorem w698253 {A A₁ A₂ B₂ B₃ B₁ B : Scheme.{u}}
    (a1 : A = A₁) (a2 : A₁ = A₂) (w747348 : B₂ = B₁) (w583709 : B₁ = B)
    (a : A = A₂) (w462446 : B₂ = B₃) (w810668 : B₃ = B) (c : A₂ ⟶ B₂) :
    eqToHom a1 ≫ eqToHom a2 ≫ c ≫ eqToHom w747348 ≫ eqToHom w583709 =
      eqToHom a ≫ (c ≫ eqToHom w462446) ≫ eqToHom w810668 := by
  subst a1
  subst a2
  subst w747348
  subst w583709
  subst w462446
  simp

private theorem w159389 {A A₁ B B₁ : Scheme.{u}} (e1 : A = A₁) (e2 : B = B₁)
    (c : A₁ ⟶ B₁) (f : A ⟶ B) (hf : f = eqToHom e1 ≫ c ≫ eqToHom e2.symm)
    (J : A₁.IdealSheafData) (K : B₁.IdealSheafData) (w513829 : J = K.comap c) :
    J.comap (eqToHom e1) = (K.comap (eqToHom e2)).comap f := by
  subst hf
  subst w513829
  subst e1
  subst e2
  simp

private theorem w726556 {A A₁ B B₁ : Scheme.{u}} (u : A ⟶ A₁) (β : B ≅ B₁)
    (c : A₁ ⟶ B₁) (J : A₁.IdealSheafData) (K : B₁.IdealSheafData) (w513829 : J = K.comap c)
    (p1 : A₁ = A₁) (p2 : B₁ = B₁) :
    J.comap u = (K.comap β.hom).comap (u ≫ eqToHom p1 ≫ c ≫ eqToHom p2 ≫ β.inv) := by
  subst w513829
  have hb : u ≫ eqToHom p1 ≫ c ≫ eqToHom p2 ≫ β.inv = u ≫ c ≫ β.inv := by simp
  have hb2 : (u ≫ c ≫ β.inv) ≫ β.hom = u ≫ c := by simp
  rw [hb, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hb2]

private theorem w052589 {P Q A B : Scheme.{u}} (u : P ⟶ Q)
    (α : P ≅ A) (β : Q ≅ B) (G : A ⟶ B)
    (hz : u ≫ β.hom = α.hom ≫ G)
    (J : P.IdealSheafData) (K : Q.IdealSheafData) (w513829 : J = K.comap u) :
    J.comap α.inv = (K.comap β.inv).comap G := by
  have h1 : α.inv ≫ u ≫ β.hom = G := by
    rw [hz, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have w036682 : α.inv ≫ u = G ≫ β.inv := by
    rw [← h1, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  subst w513829
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, w036682]

private theorem w693853 {X : Scheme.{u}} (s : w389887 X)
    (t : w389887 (s.obj s.length)) (j : ℕ) (hj : j = s.length) :
    (s.v986445 t).center j =
      ((t.center 0).comap t.isoZero.inv).comap (eqToHom (w430808 s t hj)) := by
  subst hj
  exact w552463 s t

private theorem w709196 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : w389887 X)
    (t : w389887 (s.obj s.length)) (s' : w389887 X')
    (t' : w389887 (s'.obj s'.length))
    (D : w462905 g s'.v751272 s.v751272)
    (D' : w462905 D.v387898 t'.v751272 t.v751272)
    (i : ℕ) (hi : i ≤ (s'.v986445 t').length)
    (hlen : s'.length = s.length) (w264240 : i ≤ s'.length + t'.length) :
    w730914 g s t s' t' D D' i hi =
      (if h : i ≤ s'.length then
        eqToHom (w010241 s' t' h) ≫ eqToHom (w482395 s' i).symm ≫
          D.comp i (h.trans_eq (w390034 s').symm) ≫ eqToHom (w482395 s i) ≫
            eqToHom (w010241 s t (show i ≤ s.length by omega)).symm
      else
        (s'.w378018 t' (i - s'.length) i (by omega)).hom ≫
          eqToHom (w482395 t' (i - s'.length)).symm ≫
            D'.comp (i - s'.length)
                ((show i - s'.length ≤ t'.length by omega).trans_eq (w390034 t').symm) ≫
              eqToHom (w482395 t (i - s'.length)) ≫
                (s.w378018 t (i - s'.length) i (by omega)).inv) :=
  rfl

private theorem w828743 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : w389887 X)
    (t : w389887 (s.obj s.length)) (s' : w389887 X')
    (t' : w389887 (s'.obj s'.length))
    (D : w462905 g s'.v751272 s.v751272)
    (D' : w462905 D.v387898 t'.v751272 t.v751272)
    (i : ℕ) (hi : i < (s'.v986445 t').length) :
    (s'.v986445 t').center i =
      ((s.v986445 t).center i).comap (w730914 g s t s' t' D D' i hi.le) := by
  have hlen : s'.length = s.length :=
    (w390034 s').symm.trans (D.length_eq.trans (w390034 s))
  have hilt : i < s'.length + t'.length := hi
  rw [w709196 g s t s' t' D D' i hi.le hlen hilt.le]
  by_cases h : i ≤ s'.length
  · rw [dif_pos h]
    rcases h.lt_or_eq with hlt | heq
    · have hs : i < s.length := hlt.trans_eq hlen
      have hlt' : i < s'.v751272.length := hlt.trans_eq (w390034 s').symm
      have w513829 : s'.center i = (s.center i).comap (D.comp i hlt'.le) :=
        (w459070 s' i).symm.trans
          ((D.center_eq i hlt').trans
            (congrArg (fun I : (s.v751272.v482225 i).IdealSheafData => I.comap (D.comp i hlt'.le))
              (w459070 s i)))
      rw [w568014 s' t' hlt, w568014 s t hs]
      refine w159389 (w010241 s' t' hlt.le)
        (w010241 s t hs.le) (D.comp i hlt'.le) _ ?_ _ _ w513829
      exact w028242 _ _ _ _ _ _ _
    · subst heq
      have h0 : (0 : ℕ) < t'.v751272.length := by
        rw [w390034]
        omega
      have w922698 : t.v751272.isoZero.hom = t.isoZero.hom :=
        congrArg (fun e : t.v751272.v482225 0 ≅ s.obj s.length => e.hom) (w635713 t)
      have hz2 : t'.v751272.isoZero.hom = t'.isoZero.hom :=
        congrArg (fun e : t'.v751272.v482225 0 ≅ s'.obj s'.length => e.hom) (w635713 t')
      have hz : D'.comp 0 h0.le ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.v387898 := by
        rw [← w922698, ← hz2]
        exact D'.comp_zero
      have hc0 : t'.center 0 = (t.center 0).comap (D'.comp 0 h0.le) :=
        (w459070 t' 0).symm.trans
          ((D'.center_eq 0 h0).trans
            (congrArg (fun I : (t.v751272.v482225 0).IdealSheafData => I.comap (D'.comp 0 h0.le))
              (w459070 t 0)))
      obtain ⟨u, hzu, hcu⟩ : ∃ u : t'.obj 0 ⟶ t.obj 0,
          u ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.v387898 ∧
            t'.center 0 = (t.center 0).comap u :=
        ⟨D'.comp 0 h0.le, hz, hc0⟩
      have w513829 : (t'.center 0).comap t'.isoZero.inv =
          ((t.center 0).comap t.isoZero.inv).comap D.v387898 :=
        w052589 u t'.isoZero t.isoZero D.v387898 hzu (t'.center 0)
          (t.center 0) hcu
      rw [w693853 s' t' s'.length rfl,
        w693853 s t s'.length hlen]
      refine w159389 (w430808 s' t' rfl)
        (w430808 s t hlen) D.v387898 _ ?_ _ _ w513829
      rw [w462905.w927902]
      exact w698253 _ _ _ _ _ _ _ _
  · rw [dif_neg h]
    have w578897 : i = s'.length + (i - s'.length) := by omega
    have w053627 : i = s.length + (i - s'.length) := by omega
    have hk : i - s'.length < t'.v751272.length := by
      rw [w390034]
      omega
    have w513829 : t'.center (i - s'.length) =
        (t.center (i - s'.length)).comap (D'.comp (i - s'.length) hk.le) :=
      (w459070 t' (i - s'.length)).symm.trans
        ((D'.center_eq (i - s'.length) hk).trans
          (congrArg
            (fun I : (t.v751272.v482225 (i - s'.length)).IdealSheafData =>
              I.comap (D'.comp (i - s'.length) hk.le))
            (w459070 t (i - s'.length))))
    rw [w556209 s' t' (i - s'.length) i w578897,
      w556209 s t (i - s'.length) i w053627]
    exact w726556 (s'.w378018 t' (i - s'.length) i w578897).hom
      (s.w378018 t (i - s'.length) i w053627) (D'.comp (i - s'.length) hk.le)
      (t'.center (i - s'.length)) (t.center (i - s'.length)) w513829
      (w482395 t' (i - s'.length)).symm (w482395 t (i - s'.length))

end w389887

namespace w462905

def v986445 {X' X : Scheme.{u}} {g : X' ⟶ X} (s : w389887 X)
    (t : w389887 (s.obj s.length)) (s' : w389887 X')
    (t' : w389887 (s'.obj s'.length))
    (D : w462905 g s'.v751272 s.v751272)
    (D' : w462905 D.v387898 t'.v751272 t.v751272) :
    w462905 g (s'.v986445 t').v751272 (s.v986445 t).v751272 :=
  w389887.w071544 g (s'.v986445 t') (s.v986445 t)
    (w389887.w434070 g s t s' t' D D')
    (w389887.w730914 g s t s' t' D D')
    (w389887.w225864 g s t s' t' D D')
    (w389887.w675208 g s t s' t' D D')
    (w389887.w828743 g s t s' t' D D')

end w462905

theorem w851975 {X' X : Scheme.{u}} {g : X' ⟶ X} (s : w389887 X)
    (t : w389887 (s.obj s.length)) (s' : w389887 X')
    (t' : w389887 (s'.obj s'.length))
    (D : w462905 g s'.v751272 s.v751272)
    (D' : w462905 D.v387898 t'.v751272 t.v751272) :
    w095652 g (s'.v986445 t').v751272 (s.v986445 t).v751272 :=
  (w462905.v986445 s t s' t' D D').w414253

theorem w899603 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (w819959 p I m E).tow389887 = w389887.empty X :=
  w200154 p I m E

namespace w519411

theorem w551127 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (t : w519411
      ((w819959 p I m E).proj (w819959 p I m E).tow389887.length ≫ p)
      ((w819959 p I m E).ideal (w819959 p I m E).tow389887.length) m
      ((w819959 p I m E).boundary (w819959 p I m E).tow389887.length))
    (hinv : w863653.{u}) :
    ((w819959 p I m E).v986445 t hinv).w134221.tow129261.v472058
      t.w134221.tow129261 := by
  have h0 : (w819959 p I m E).tow389887.length = 0 :=
    w099519 p I m E
  have hpf : ∀ i : ℕ, i = (w819959 p I m E).tow389887.length + i := by
    intro i
    omega
  have hlen : ((w819959 p I m E).v986445 t hinv).tow389887.length
      = t.tow389887.length := by
    have h1 : ((w819959 p I m E).v986445 t hinv).tow389887.length
        = (w819959 p I m E).tow389887.length + t.tow389887.length :=
      w519411.w811290 _ _ hinv
    omega
  have w579418 : ((w819959 p I m E).tow389887.w378018 t.tow389887 0 0
        (hpf 0)).hom ≫ t.tow389887.isoZero.hom
      = eqToHom (w389887.w430808 (w819959 p I m E).tow389887
          t.tow389887 h0.symm) := by
    rw [w389887.w104847, Category.assoc, Iso.inv_hom_id]
    exact Category.comp_id _
  refine w389887.w947526
    ((w819959 p I m E).v986445 t hinv).tow389887 t.tow389887 hlen
    (fun i _ => (w819959 p I m E).tow389887.w378018 t.tow389887 i i
      (hpf i)) ?_ ?_ ?_
  · exact w579418.trans (Category.comp_id _).symm
  · intro i _
    exact (w389887.w836991 (w819959 p I m E).tow389887 t.tow389887
      i i (hpf i)).symm
  · intro i _
    exact (w389887.w556209 (w819959 p I m E).tow389887
      t.tow389887 i i (hpf i)).symm

theorem w804986 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : w519411 p I m E)
    (T : w519411 (S.proj S.tow389887.length ≫ p) (S.ideal S.tow389887.length) m
      (S.boundary S.tow389887.length))
    (hinv : w863653.{u}) (h : T.tow389887.length = 0) :
    ((S.v986445 T hinv).w134221.tow129261).v472058 S.w134221.tow129261 := by
  have hlen : (S.tow389887.v986445 T.tow389887).length = S.tow389887.length := by
    rw [w389887.w811290, h, Nat.add_zero]
  have key : (S.tow389887.v986445 T.tow389887).v751272.v472058 S.tow389887.v751272 := by
    refine w389887.w947526 (S.tow389887.v986445 T.tow389887) S.tow389887
      hlen
      (fun i hi => eqToIso (w389887.w010241 S.tow389887 T.tow389887
        (hi.trans_eq hlen))) ?_ ?_ ?_
    · simp only [eqToIso.hom]
      rw [w389887.w282334]
    · intro i hi
      have hilt : i < S.tow389887.length := lt_of_lt_of_eq hi hlen
      simp only [eqToIso.hom]
      rw [w389887.w048433 S.tow389887 T.tow389887 hilt]
      simp
    · intro i hi
      have hilt : i < S.tow389887.length := lt_of_lt_of_eq hi hlen
      simp only [eqToIso.hom]
      rw [w389887.w568014 S.tow389887 T.tow389887 hilt]
  have e1 : (S.v986445 T hinv).w134221.tow129261
      = (S.tow389887.v986445 T.tow389887).v751272 :=
    w519411.w083339 (S.v986445 T hinv)
  have e2 : S.w134221.tow129261 = S.tow389887.v751272 :=
    w519411.w083339 S
  rw [e1, e2]
  exact key

theorem w851975 {k : Type u} [Field k] {X' X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} (g : X' ⟶ X)
    (S : w519411 p I m E)
    (T : w519411 (S.proj S.tow389887.length ≫ p) (S.ideal S.tow389887.length) m
      (S.boundary S.tow389887.length))
    (S' : w519411 p' I' m E')
    (T' : w519411 (S'.proj S'.tow389887.length ≫ p')
      (S'.ideal S'.tow389887.length) m (S'.boundary S'.tow389887.length))
    (hinv : w863653.{u})
    (D : w462905 g S'.w134221.tow129261 S.w134221.tow129261)
    (D' : w462905 D.v387898 T'.w134221.tow129261 T.w134221.tow129261) :
    w095652 g ((S'.v986445 T' hinv).w134221.tow129261)
      ((S.v986445 T hinv).w134221.tow129261) := by
  exact _root_.w947660.w851975 (g := g) S.tow389887 T.tow389887
    S'.tow389887 T'.tow389887 D D'

end w519411

end w947660

end
