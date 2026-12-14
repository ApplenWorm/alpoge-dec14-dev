import Mathlib
import R.M61719
import R.M98547
import R.M04576
import R.M02195
import R.M40628
import R.M19847
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace w947660

private theorem w774796 {X X' : Scheme.{u}} (s : w129261 X)
    (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.w254409 φ).w011900 i = pullback.fst φ (s.w011900 i) := by
  induction i with
  | zero =>
    rw [w129261.w019596, w129261.w444666]
  | succ n ih =>
    have hb : (s.w254409 φ).w058096 n ≫ (s.w254409 φ).w011900 n
        = (s.w254409 φ).w011900 (n + 1) := by
      rw [w129261.w576399]
      exact w129261.w258410 _ _
    rw [← hb, ih, w129261.w196058]
    exact w129261.w238499 s φ _

theorem w129261.w186252 {X X' : Scheme.{u}} (s : w129261 X)
    (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.w254409 φ).w011900 i
      = eqToHom (s.w795267 φ i) ≫ pullback.fst φ (s.w011900 i) := by
  rw [w774796]
  exact (Category.id_comp _).symm

structure w985959 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : w129261 W) where
  iso : ∀ i : ℕ, i ≤ t.length → (w818857 g t i ≅ w376773 g t i)
  comp_fst : ∀ (i : ℕ) (hi : i ≤ t.length),
    (iso i hi).hom ≫ pullback.fst (pullback.snd g g) (t.w011900 i)
      = pullback.fst (pullback.fst g g) (t.w011900 i)
  w056331 : ∀ (i : ℕ) (hi : i < t.length),
    ((t.center i).comap (pullback.snd (pullback.snd g g) (t.w011900 i))).comap
        (iso i hi.le).hom
      = (t.center i).comap (pullback.snd (pullback.fst g g) (t.w011900 i))
  w900059 : ∀ (i : ℕ) (hi : i < t.length),
    (iso (i + 1) (Nat.succ_le_of_lt hi)).hom ≫ t.v890150 (pullback.snd g g) (Nat.le_succ i)
      = t.v890150 (pullback.fst g g) (Nat.le_succ i) ≫ (iso i hi.le).hom

private structure w421290 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : w129261 W)
    (D : w985959 g t) (n : ℕ) where
  X : Scheme.{u}
  str : X ⟶ Y
  w868153 : t.v482225 n ⟶ X
  hsq : n ≤ t.length → IsPullback w868153 (t.w011900 n) str g
  w152636 : ∀ hn : n ≤ t.length,
    (D.iso n hn).hom ≫ pullback.snd (pullback.snd g g) (t.w011900 n) ≫ w868153
      = pullback.snd (pullback.fst g g) (t.w011900 n) ≫ w868153

private structure w197968 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : w129261 W)
    (D : w985959 g t) (n : ℕ) (P : w421290 g t D n) where
  next : w421290 g t D (n + 1)
  down : next.X ⟶ P.X
  w481399 : P.X.IdealSheafData
  w289653 : n < t.length → w718279 down w481399
  hpb : n < t.length → IsPullback next.w868153 (t.w058096 n) down P.w868153
  w362383 : n < t.length → t.center n = w481399.comap P.w868153

private def w801153 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : w129261 W)
    (D : w985959 g t) : w421290 g t D 0 where
  X := Y
  str := 𝟙 Y
  w868153 := t.w011900 0 ≫ g
  hsq := fun _ => (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  w152636 := fun h0 => by
    have c1 : pullback.fst (pullback.fst g g) (t.w011900 0) ≫ pullback.fst g g
        = pullback.snd (pullback.fst g g) (t.w011900 0) ≫ t.w011900 0 := pullback.condition
    have c2 : pullback.fst (pullback.snd g g) (t.w011900 0) ≫ pullback.snd g g
        = pullback.snd (pullback.snd g g) (t.w011900 0) ≫ t.w011900 0 := pullback.condition
    have w915672 : pullback.fst g g ≫ g = pullback.snd g g ≫ g := pullback.condition
    have hf := D.comp_fst 0 h0
    calc (D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.w011900 0) ≫
          (t.w011900 0 ≫ g)
        = ((D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.w011900 0) ≫
            t.w011900 0) ≫ g := by
          simp only [Category.assoc]
      _ = (pullback.fst (pullback.fst g g) (t.w011900 0) ≫ pullback.snd g g) ≫ g := by
          rw [← c2, ← Category.assoc, hf]
      _ = (pullback.fst (pullback.fst g g) (t.w011900 0) ≫ pullback.fst g g) ≫ g := by
          rw [Category.assoc, Category.assoc, w915672]
      _ = pullback.snd (pullback.fst g g) (t.w011900 0) ≫ (t.w011900 0 ≫ g) := by
          rw [c1, Category.assoc]

private def w632104 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : w129261 W) (D : w985959 g t)
    (n : ℕ) (P : w421290 g t D n) : w197968 g t D n P :=
  if hn : n < t.length then
    let S := w497665 g t hn P.str P.w868153 (P.hsq hn.le) (D.iso n hn.le)
      (D.iso (n + 1) (Nat.succ_le_of_lt hn)) (D.w900059 n hn) (D.w056331 n hn)
      (D.comp_fst n hn.le) (P.w152636 hn.le)
    { next :=
        { X := S.total
          str := S.w001218
          w868153 := S.w191866
          hsq := fun _ => S.w149790
          w152636 := fun _ => S.w776003 }
      down := S.down
      w481399 := S.w421159
      w289653 := fun _ => S.w669228
      hpb := fun _ => S.w090225
      w362383 := fun _ => S.w056331.symm }
  else
    { next :=
        { X := t.v482225 (n + 1)
          str := t.w011900 (n + 1) ≫ g
          w868153 := 𝟙 (t.v482225 (n + 1))
          hsq := fun hle => absurd (Nat.lt_of_succ_le hle) hn
          w152636 := fun hle => absurd (Nat.lt_of_succ_le hle) hn }
      down := t.w058096 n ≫ P.w868153
      w481399 := ⊤
      w289653 := fun hlt => absurd hlt hn
      hpb := fun hlt => absurd hlt hn
      w362383 := fun hlt => absurd hlt hn }

private def w965337 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : w129261 W) (D : w985959 g t)
    (n : ℕ) : w421290 g t D n :=
  Nat.rec (motive := fun m => w421290 g t D m) (w801153 g t D)
    (fun m P => (w632104 g t D m P).next) n

private def w405102 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : w129261 W) (D : w985959 g t)
    (n : ℕ) : Scheme.{u} :=
  (w965337 g t D n).X

private def w490430 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : w129261 W) (D : w985959 g t)
    (n : ℕ) : w405102 g t D (n + 1) ⟶ w405102 g t D n :=
  (w632104 g t D n (w965337 g t D n)).down

private def w299752 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : w129261 W) (D : w985959 g t) :
    ℕᵒᵖ ⥤ Scheme.{u} :=
  Functor.ofOpSequence (w490430 g t D)

private def w404681 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : w129261 W) (D : w985959 g t) :
    w129261 Y where
  length := t.length
  w719260 := w299752 g t D
  isoZero := Iso.refl Y
  center := fun i => (w632104 g t D i (w965337 g t D i)).w481399
  w422292 := fun i hi => by
    have w428092 : (w299752 g t D).map (homOfLE (Nat.le_succ i)).op = w490430 g t D i :=
      Functor.ofOpSequence_map_homOfLE_succ (w490430 g t D) i
    rw [w428092]
    exact (w632104 g t D i (w965337 g t D i)).w289653 hi

private theorem w241195 {W Y : Scheme.{u}} (g : W ⟶ Y)
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : w129261 W)
    (D : w985959 g t) : ∃ s : w129261 Y, w095652 g t s := by
  refine ⟨w404681 g t D, rfl, fun i _ => (w965337 g t D i).w868153, ?_, ?_, ?_⟩
  · show (w965337 g t D 0).w868153 ≫ (w404681 g t D).isoZero.hom = t.isoZero.hom ≫ g
    have h0 : (w965337 g t D 0).w868153 = t.w011900 0 ≫ g := rfl
    rw [h0, w129261.w019596]
    exact Category.comp_id _
  · intro i hi
    have w428092 : (w404681 g t D).w058096 i = w490430 g t D i := by
      rw [w129261.w576399, w129261.w699918]
      exact Functor.ofOpSequence_map_homOfLE_succ (w490430 g t D) i
    rw [w428092]
    exact (w632104 g t D i (w965337 g t D i)).hpb hi
  · intro i hi
    exact (w632104 g t D i (w965337 g t D i)).w362383 hi

theorem w473221 {W Y : Scheme.{u}}
    (g : W ⟶ Y) [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : w129261 W)
    (h : (t.w254409 (pullback.fst g g)).v472058 (t.w254409 (pullback.snd g g))) :
    ∃ s : w129261 Y, w095652 g t s := by
  obtain ⟨-, e, w579418, w424931, w362383⟩ := h
  have w159769 : (t.w254409 (pullback.fst g g)).length = t.length :=
    t.w396106 (pullback.fst g g)
  refine w241195 g t
    { iso := fun i hi => e i (by rw [w159769]; exact hi)
      comp_fst := ?_
      w056331 := ?_
      w900059 := ?_ }
  · intro i hi
    have key := w129261.w278859 (t.w254409 (pullback.fst g g))
      (t.w254409 (pullback.snd g g)) _ e w424931 w579418 i (by rw [w159769]; exact hi)
    rw [w774796, w774796] at key
    exact key
  · intro i hi
    have key := w362383 i (by rw [w159769]; exact hi)
    rw [w129261.w417397, w129261.w417397] at key
    exact key
  · intro i hi
    have key := w424931 i (by rw [w159769]; exact hi)
    rw [w129261.w196058, w129261.w196058] at key
    exact key

end w947660
