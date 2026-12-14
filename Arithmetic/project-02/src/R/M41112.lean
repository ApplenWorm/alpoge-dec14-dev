import Mathlib
import R.M98547
import R.M66304
import R.M29553
import R.M04576
import R.M91027
import R.M42939
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

def w535376 : Prop :=
  ∀ (T : w933046.{u}), T.v225906 →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData), w718279 π Z →
      ∀ x' : ↥X', x' ∉ (w642662 π Z).support →
        ∀ A : T.scheme.IdealSheafData, w900427 (A.comap π) x' = w900427 A (π x')

theorem w359120 (h : w565862.{u}) :
    w535376.{u} :=
  h.w696851

theorem w440781 (w969259 : w535376.{u})
    (T : w933046.{u}) (hT : T.v225906) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : w718279 π Z)
    (J : T.scheme.IdealSheafData) (μ : ℕ)
    (w512847 : (↑Z.support : Set ↥T.scheme) ⊆ w185976 J μ)
    (J' : X'.IdealSheafData)
    (hJ' : w642662 π Z ^ μ * J' = J.comap π)
    (c : ℕ) (hc : c ≤ μ) :
    w185976 J' c ⊆ ⇑π ⁻¹' w185976 J c := by
  intro x' hx'
  rw [Set.mem_preimage, w995370]
  by_cases hE : x' ∈ (w642662 π Z).support
  · have hmem : x' ∈ (↑(Z.comap π).support : Set ↥X') := by
      rw [← w319826 π Z]
      exact hE
    have w679322 : π x' ∈ (↑Z.support : Set ↥T.scheme) := by
      simpa [AlgebraicGeometry.Scheme.IdealSheafData.w987728] using hmem
    have h2 : (μ : ℕ∞) ≤ w900427 J (π x') := (w995370 J μ (π x')).1 (w512847 w679322)
    exact le_trans (by exact_mod_cast hc) h2
  · have h1 : w900427 (J.comap π) x' = w900427 J (π x') := w969259 T hT X' π Z hπ x' hE J
    have h2 := w926251 (w642662 π Z ^ μ) J' x'
    rw [hJ', h1] at h2
    have h3 : (c : ℕ∞) ≤ w900427 J' x' := (w995370 J' c x').1 hx'
    exact le_trans h3 (le_trans le_add_self h2)

private theorem w682295 {X : Scheme.{u}} (s : w129261 X) {i : ℕ} (h : i ≤ i)
    (x : ↥(s.v482225 i)) : s.v105279 h x = x :=
  congrFun (congrArg (fun f : s.v482225 i ⟶ s.v482225 i => (f : ↥(s.v482225 i) → ↥(s.v482225 i)))
    (s.w711817 h)) x

private theorem w330937 {X : Scheme.{u}} (s : w129261 X) {i j l : ℕ} (hij : i ≤ j)
    (hjl : j ≤ l) (x : ↥(s.v482225 l)) :
    s.v105279 hij (s.v105279 hjl x) = s.v105279 (hij.trans hjl) x := by
  have h := s.w579160 hij hjl
  calc s.v105279 hij (s.v105279 hjl x) = (s.v105279 hjl ≫ s.v105279 hij) x := rfl
    _ = s.v105279 (hij.trans hjl) x := by rw [h]

namespace w570236

theorem w941945 (w969259 : w535376.{u})
    (T : w933046.{u}) (s : T.v623521)
    (w107972 : ∀ i ≤ s.tow129261.length, (T.v538031 s i).v225906)
    (i : ℕ) (hi : i < s.tow129261.length) (c : ℕ) (hc : c ≤ T.mult) :
    w185976 (s.ideal (i + 1)) c ⊆
      ⇑(s.tow129261.w058096 i) ⁻¹' w185976 (s.ideal i) c := by
  have w731994 := w107972 i (le_of_lt hi)
  exact w440781 w969259 (T.v538031 s i) w731994
    (s.tow129261.center i) (s.tow129261.v482225 (i + 1)) (s.tow129261.w058096 i)
    (s.tow129261.w836267 i hi) (s.ideal i) T.mult (s.w425098 i hi)
    (s.ideal (i + 1)) (s.w723795 i hi) c hc

theorem w549749 (w969259 : w535376.{u})
    (T : w933046.{u}) (s : T.v623521)
    (w107972 : ∀ i ≤ s.tow129261.length, (T.v538031 s i).v225906)
    (c : ℕ) (hc : c ≤ T.mult) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ s.tow129261.length) :
    w185976 (s.ideal j) c ⊆ ⇑(s.tow129261.v105279 hij) ⁻¹' w185976 (s.ideal i) c := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base =>
      intro _ x hx
      rw [Set.mem_preimage, w682295]
      exact hx
  | succ j hij ih =>
      intro hj1
      have w350317 : j < s.tow129261.length := Nat.lt_of_succ_le hj1
      have w424931 := w941945 w969259 T s w107972 j w350317 c hc
      have w680186 := ih (le_of_lt w350317)
      intro x hx
      rw [Set.mem_preimage]
      have h1 : s.tow129261.w058096 j x ∈ w185976 (s.ideal j) c := w424931 hx
      have h2 : s.tow129261.v105279 hij (s.tow129261.w058096 j x) ∈
          w185976 (s.ideal i) c := w680186 h1
      rw [s.tow129261.w576399 j, w330937] at h2
      exact h2

end w570236

end w947660
