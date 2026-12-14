import Mathlib
import R.M26590
import R.M29553
import R.M20108
import R.M95754
import R.M80962

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace w947660

variable (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
  (I : X.IdealSheafData) (m : ℕ)

theorem w583519
    (h : w308203 k p I m) (x : X) :
    w900427 I x = 0 ∨ (m : ℕ∞) ≤ w900427 I x := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · right
    simp
  have hm1 : 1 ≤ m := hpos
  by_cases h0 : w900427 I x = 0
  · exact Or.inl h0
  right
  have hlt : m - 1 < m := by omega
  have hle : w636749 k p (m - 1) I ^ m ≤ I ^ (m - (m - 1)) :=
    w308203.v049081 k p h hlt
  have hsub : m - (m - 1) = 1 := by omega
  rw [hsub, pow_one] at hle
  have w472461 : w900427 I x ≤ w900427 (w636749 k p (m - 1) I ^ m) x :=
    w599721 hle x
  rw [w839362 k p (w636749 k p (m - 1) I) m x] at w472461
  have w713276 : w900427 (w636749 k p (m - 1) I) x ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at w472461
    exact h0 (le_antisymm w472461 (by exact zero_le))
  have hmem : x ∈ (w636749 k p (m - 1) I).support := by
    by_contra hc
    exact w713276 ((w392610 _ x).mpr hc)
  have heq := w094262 k p I hm1
  have hx : x ∈ w185976 I m := by
    rw [← heq]
    exact hmem
  exact (w995370 I m x).mp hx

theorem w616707
    (h : w308203 k p I m) (hm : 1 ≤ m) :
    w185976 I m = w185976 I 1 := by
  apply Set.Subset.antisymm
  · exact w178857 I hm
  · intro x hx
    rw [w995370] at hx ⊢
    rcases w583519 k p I m h x with h0 | h0
    · rw [h0] at hx
      simp at hx
    · exact h0

theorem w340657
    (h : w308203 k p I m) (hm : 1 ≤ m) :
    w185976 I m = (I.support : Set X) := by
  ext x
  rw [w995370]
  constructor
  · intro hx
    have h1 : (1 : ℕ∞) ≤ w900427 I x := le_trans (by exact_mod_cast hm) hx
    exact (w723165 I x).mp h1
  · intro hx
    have hx' : x ∈ I.support := hx
    have w713276 : w900427 I x ≠ 0 := fun h0 =>
      (w392610 I x).mp h0 hx'
    rcases w583519 k p I m h x with h0 | h0
    · exact absurd h0 w713276
    · exact h0

theorem w768529
    (h : w308203 k p I m) {x : X} (hx : x ∈ I.support) :
    (m : ℕ∞) ≤ w900427 I x := by
  rcases w583519 k p I m h x with h0 | h0
  · exact absurd ((w392610 I x).mp h0) (by exact fun hc => hc hx)
  · exact h0

theorem w803843
    (h : w308203 k p I m) {x : X} (hx : x ∈ I.support) :
    x ∈ w185976 I m :=
  (w995370 I m x).mpr (w768529 k p I m h hx)

theorem w909167
    (h : w308203 k p I m) :
    (I.support : Set X) ⊆ w185976 I m :=
  fun _ hx => w803843 k p I m h hx

end w947660
