import Mathlib
import R.M73586
import R.M98547
import R.M29553
import R.M55916
import R.M80962
import R.M91027
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w570236

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem w019596 (s : w570236 p I m E) :
    s.tow129261.w011900 0 = s.tow129261.isoZero.hom := by
  have h0 : s.tow129261.v105279 (le_refl 0) = 𝟙 (s.tow129261.v482225 0) := by
    rw [w129261.w699918]
    have w759487 : (CategoryTheory.homOfLE (le_refl (0 : ℕ))).op = 𝟙 (Opposite.op (0 : ℕ)) := rfl
    rw [w759487, CategoryTheory.Functor.map_id]
  rw [w129261.w521459, h0, Category.id_comp]

theorem w140919 (s : w570236 p I m E) (i : ℕ)
    (x : ↥(s.tow129261.v482225 (i + 1))) :
    (s.tow129261.w011900 (i + 1)).base x =
      (s.tow129261.w011900 i).base ((s.tow129261.w058096 i).base x) := by
  have h : s.tow129261.w058096 i ≫ s.tow129261.w011900 i =
      s.tow129261.w011900 (i + 1) := by
    rw [s.tow129261.w576399 i]
    exact s.tow129261.w258410 (Nat.le_succ i)
  rw [← h]
  rfl

theorem w193844 (s : w570236 p I m E) {j i : ℕ} (hj : j ≤ i)
    (x : ↥(s.tow129261.v482225 (i + 1))) :
    (s.tow129261.v105279 (hj.trans (Nat.le_succ i))).base x =
      (s.tow129261.v105279 hj).base ((s.tow129261.w058096 i).base x) := by
  have h : s.tow129261.w058096 i ≫ s.tow129261.v105279 hj =
      s.tow129261.v105279 (hj.trans (Nat.le_succ i)) := by
    rw [s.tow129261.w576399 i]
    exact s.tow129261.w579160 hj (Nat.le_succ i)
  rw [← h]
  rfl

theorem v187345 (s : w570236 p I m E) (i : ℕ) (hi : i ≤ s.tow129261.length) :
    (s.boundary i).length = E.length + i := by
  revert hi
  induction i with
  | zero =>
    intro _
    simp [s.boundary_zero]
  | succ n ih =>
    intro hi
    have hn : n < s.tow129261.length := Nat.lt_of_succ_le hi
    have h1 : (s.boundary (n + 1)).length = (s.boundary n).length + 1 := by
      rw [s.w014886 n hn]
      simp
    have h2 : (s.boundary n).length = E.length + n := ih (le_of_lt hn)
    omega

theorem w356017 (s : w570236 p I m E) (i : ℕ)
    (hi : i < s.tow129261.length) :
    (s.ideal i).comap (s.tow129261.w058096 i) ≤ s.ideal (i + 1) := by
  rw [← s.w723795 i hi]
  exact fun U => Ideal.mul_le_right

theorem w051137 (s : w570236 p I m E) (i : ℕ)
    (hi : i < s.tow129261.length) :
    (((s.ideal (i + 1)).support : Set ↥(s.tow129261.v482225 (i + 1)))) ⊆
      ⇑(s.tow129261.w058096 i).base ⁻¹'
        (((s.ideal i).support : Set ↥(s.tow129261.v482225 i))) := by
  refine subset_trans (SetLike.coe_subset_coe.mpr
    (Scheme.IdealSheafData.support_antitone (s.w356017 i hi))) ?_
  exact (Scheme.IdealSheafData.support_comap _ _).le

theorem w264663 (s : w570236 p I m E) (i : ℕ)
    (hi : i ≤ s.tow129261.length) :
    (((s.ideal i).support : Set ↥(s.tow129261.v482225 i))) ⊆
      ⇑(s.tow129261.w011900 i).base ⁻¹' ((I.support : Set ↥X)) := by
  revert hi
  induction i with
  | zero =>
    intro _
    rw [s.w263128, s.w019596]
    exact (Scheme.IdealSheafData.support_comap _ _).le
  | succ n ih =>
    intro hi x hx
    have hn : n < s.tow129261.length := Nat.lt_of_succ_le hi
    have h1 : (s.tow129261.w058096 n).base x ∈
        ((s.ideal n).support : Set ↥(s.tow129261.v482225 n)) :=
      s.w051137 n hn hx
    have h2 : (s.tow129261.w011900 n).base ((s.tow129261.w058096 n).base x) ∈
        (I.support : Set ↥X) := ih (le_of_lt hn) h1
    show (s.tow129261.w011900 (n + 1)).base x ∈ (I.support : Set ↥X)
    rw [s.w140919 n x]
    exact h2

theorem w067724 (s : w570236 p I m E) (hm : 1 ≤ m) (i : ℕ)
    (hi : i < s.tow129261.length) :
    (((s.tow129261.center i).support : Set ↥(s.tow129261.v482225 i))) ⊆
      ⇑(s.tow129261.w011900 i).base ⁻¹' ((I.support : Set ↥X)) := by
  intro x hx
  have h1 : x ∈ w185976 (s.ideal i) m := s.w425098 i hi hx
  have h2 : x ∈ w185976 (s.ideal i) 1 :=
    w178857 (s.ideal i) hm h1
  have h3 : x ∈ ((s.ideal i).support : Set ↥(s.tow129261.v482225 i)) :=
    (w344998 (s.ideal i) x).mp h2
  exact s.w264663 i (le_of_lt hi) h3

theorem w512923 (s : w570236 p I m E) (hm : 1 ≤ m) :
    s.tow129261.w602982 ((I.support : Set ↥X)) := by
  intro i hi
  exact s.w067724 hm i hi

end w570236

theorem w933046.v225906.v980632 {T : w933046.{u}} (hV : T.v225906) :
    AlgebraicGeometry.IsNoetherian T.scheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType T.w011900 := hV.w921582
  have : AlgebraicGeometry.QuasiCompact T.w011900 := hV.w004176
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  exact w811734 T.w011900

end w947660
