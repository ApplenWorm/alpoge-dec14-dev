import Mathlib
import R.M25534
import R.M66304
import R.M40120
import R.M09965
import R.M97060
import R.M61815
import R.M26590
import R.M29553
import R.M55916
import R.M95754
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

private theorem w354179 (a : ℕ∞) (m : ℕ) :
    a ≤ (m : ℕ∞) ↔ ¬ ((m + 1 : ℕ) : ℕ∞) ≤ a := by
  induction a using ENat.recTopCoe with
  | top =>
      refine iff_of_false ?_ ?_
      · intro h
        have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans le_top h
        have h2 : m + 1 ≤ m := by exact_mod_cast h1
        omega
      · exact fun h => h le_top
  | coe n =>
      constructor
      · intro h h'
        have h1 : n ≤ m := by exact_mod_cast h
        have h2 : m + 1 ≤ n := by exact_mod_cast h'
        omega
      · intro h
        have h2 : n ≤ m := by
          by_contra hc
          exact h (by exact_mod_cast (by omega : m + 1 ≤ n))
        exact_mod_cast h2

theorem w699903 {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ)
    (x : X) :
    w900427 I x ≤ (m : ℕ∞) ↔ x ∉ w185976 I (m + 1) := by
  rw [w995370]
  exact w354179 (w900427 I x) m

theorem w047348 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (x : X) :
    x ∉ (w636749 k p m I).support ↔ w900427 I x ≤ (m : ℕ∞) := by
  have h0 := w094262 k p I (m := m + 1) (hm := by omega)
  rw [Nat.add_sub_cancel] at h0
  have hiff : x ∈ (w636749 k p m I).support ↔ x ∈ w185976 I (m + 1) := by
    rw [← SetLike.mem_coe, h0]
  rw [w699903, hiff]

theorem w993596 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (x : X) :
    w787969 (w636749 k p m I) x = ⊤ ↔ w900427 I x ≤ (m : ℕ∞) := by
  rw [← w047348 k p I m x,
    w784718]
  simp

theorem w975638 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (w512847 : w537593 p Z E) (hπ : w718279 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : w900427 I z ≤ (m : ℕ∞)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    w900427 (w419789 π Z I m hπ hI) x₁ ≤ (m : ℕ∞) := by
  subst hx₁
  have w387345 : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w512847 hπ
  have h1 : w787969 (w636749 k p m I) (π.base x₁) = ⊤ :=
    (w993596 k p I m (π.base x₁)).2 hz
  have h2 : (w636749 k p m I).comap π ≤
      w642662 π Z ^ (m - m) *
        w636749 k (π ≫ p) m (w419789 π Z I m hπ hI) :=
    w927839 k p π Z E w512847 hπ I m hI m le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at h2
  have h3 : w787969 ((w636749 k p m I).comap π) x₁ = ⊤ := by
    rw [w653483, h1, Ideal.map_top]
  have h4 := w249284 h2 x₁
  rw [h3, top_le_iff] at h4
  exact (w993596 k (π ≫ p)
    (w419789 π Z I m hπ hI) m x₁).1 h4

theorem w400987 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (w512847 : w537593 p Z E) (hπ : w718279 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (x₁ : X₁) (hx₁ : w900427 I (π.base x₁) ≤ (m : ℕ∞)) :
    w900427 (w419789 π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  w975638 k p π Z E w512847 hπ I m hI (π.base x₁) hx₁ x₁ rfl

theorem w756199 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (w512847 : w537593 p Z E) (hπ : w718279 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : ¬ (((m + 1 : ℕ) : ℕ∞) ≤ w900427 I z)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    w900427 (w419789 π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  w975638 k p π Z E w512847 hπ I m hI z
    ((w699903 I m z).2 hz) x₁ hx₁

theorem w292254 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (w512847 : w537593 p Z E) (hπ : w718279 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : ∀ᶠ y in nhds z, w900427 I y ≤ (m : ℕ∞)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    w900427 (w419789 π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  w975638 k p π Z E w512847 hπ I m hI z hz.self_of_nhds x₁ hx₁

theorem w476453 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (w512847 : w537593 p Z E) (hπ : w718279 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (h : ∀ x : X, w900427 I x ≤ (m : ℕ∞)) (x₁ : X₁) :
    w900427 (w419789 π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  w975638 k p π Z E w512847 hπ I m hI (π.base x₁) (h (π.base x₁)) x₁ rfl

theorem w055247 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (w512847 : w537593 p Z E) (hπ : w718279 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) :
    w185976 (w419789 π Z I m hπ hI) (m + 1) ⊆
      ⇑π.base ⁻¹' w185976 I (m + 1) := by
  intro x₁ hx₁
  by_contra hz
  rw [Set.mem_preimage, w995370] at hz
  have h := w756199 k p π Z E w512847 hπ I m hI
    (π.base x₁) hz x₁ rfl
  rw [w995370] at hx₁
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans hx₁ h
  have hcontra : m + 1 ≤ m := by exact_mod_cast hle
  omega

theorem w206803 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (w512847 : w537593 p Z E) (hπ : w718279 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (h : w185976 I (m + 1) = (∅ : Set X)) :
    w185976 (w419789 π Z I m hπ hI) (m + 1) = (∅ : Set X₁) := by
  apply Set.eq_empty_of_subset_empty
  intro x₁ hx₁
  have hx' := w055247 k p π Z E w512847 hπ I m hI hx₁
  rw [h, Set.preimage_empty] at hx'
  exact hx'

end w947660
