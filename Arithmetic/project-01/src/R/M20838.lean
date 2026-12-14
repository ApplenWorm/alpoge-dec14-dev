import Mathlib
import R.M91027
import R.M37445
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w067216

def w872467 {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData) : Prop :=
  ∀ x : ↥X, ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure w799948 (T : w933046.{u}) : Prop where
  valid : T.v225906
  monomial : w872467 T.boundary T.ideal

def w797292 {n : ℕ} (J : Finset (Fin n)) : List ℕ :=
  (J.sort (· ≤ ·)).map Fin.val

theorem w702990 {n : ℕ} (J : Finset (Fin n)) :
    w797292 J = (J.sort (· ≤ ·)).map Fin.val := rfl

theorem w932174 {n : ℕ} (J : Finset (Fin n)) (a : ℕ) :
    a ∈ w797292 J ↔ ∃ j ∈ J, (j : ℕ) = a := by
  simp [w797292, List.mem_map, Finset.mem_sort]

structure v870906 (n : ℕ) : Type where
  positions : Finset (Fin n)
  rank : ℕ
  value : ℕ∞

def v870906.w797292 {n : ℕ} (K : v870906 n) : List ℕ :=
  _root_.w947660.w067216.w797292 K.positions

def v870906.v574918 {n n' : ℕ} (K : v870906 n) (K' : v870906 n') : Prop :=
  K.rank < K'.rank ∨
    (K.rank = K'.rank ∧
      (K'.value < K.value ∨
        (K.value = K'.value ∧
          List.Lex (· < ·) K.w797292 K'.w797292)))

def v870906.Le {n n' : ℕ} (K : v870906 n) (K' : v870906 n') : Prop :=
  K.v574918 K' ∨
    (K.rank = K'.rank ∧ K.value = K'.value ∧ K.w797292 = K'.w797292)

def v870906.v973109 {n : ℕ} (K : v870906 n) : v870906 (n + 1) where
  positions := K.positions.image Fin.castSucc
  rank := K.rank
  value := K.value

def v233583 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    v870906 L.length where
  positions := w488380 I m L
  rank := w814858 I m L
  value := w265872 I m L

@[simp] theorem w411216 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (v233583 I m L).positions = w488380 I m L := rfl

@[simp] theorem w083790 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (v233583 I m L).rank = w814858 I m L := rfl

@[simp] theorem w829508 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (v233583 I m L).value = w265872 I m L := rfl

@[simp] theorem w209784 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    (v233583 I m L).w797292 = w797292 (w488380 I m L) := rfl

def w742462 : Prop :=
  ∀ (T : w933046.{u}), w799948 T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
      w799948 (T.w140027 Y q h) →
      ((w814858 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (v233583 T.ideal T.mult T.boundary).Le
            (v233583 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((v233583 T.ideal T.mult T.boundary).rank =
              (v233583 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (v233583 T.ideal T.mult T.boundary).value =
              (v233583 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (v233583 T.ideal T.mult T.boundary).w797292 =
              (v233583 (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).w797292) →
          w842287 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (w842287 T.ideal T.mult T.boundary).comap h) ∧
        ((w842287 T.ideal T.mult T.boundary).comap h = ⊤ →
          (v233583 T.ideal T.mult T.boundary).v574918
              (v233583 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            w814858 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

def w612578 : Prop :=
  ∀ (n n' : ℕ) (f : Fin n → Fin n'), StrictMono f →
    ∀ J J' : Finset (Fin n), J.card = J'.card →
      (List.Lex (· < ·) (w797292 J) (w797292 J') ↔
        List.Lex (· < ·) (w797292 (J.image f)) (w797292 (J'.image f)))

end w067216

end w947660

end
