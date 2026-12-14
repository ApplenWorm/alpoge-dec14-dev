module

public import P.M97127
import P.M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w163986
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {a₂ : w696799 (w921064 p) N}
open v287062 w830403

theorem w398684 {n : ℕ} (hn : n ≠ 1) (s : OnePoint (ZMod p)) :
    w864331 p 2 ((w121142 p w383107 (w825630 p 0 n)).1 (w924615 s)) = 0 := by
  have h₀ : (w121142 p w383107 (w825630 p 0 n)).1 (e p 0) = e p 0 := w829897 w383107 _ w801631
  have h₁ : (w121142 p w383107 (w825630 p 0 n)).1 (e p 1) = e p (n + 1) := by
    have := w364255 w383107 (w825630 p 0 n) (e p 0)
    simpa using this
  have h₂ : w864331 p 2 (e p (n + 1)) = 0 := by
    rw [w049190, ite_eq_right (by omega)]
  induction s using OnePoint.rec with
  | infty => exact (congrArg _ h₁).trans h₂
  | coe s => simp [w924615, h₀, h₁, h₂]

theorem w817801 {v : v954643 p} (w573381 : v ≠ 0) (h : w864331 p 2 v = 0) :
    ∃ j, w864331 p 2 (e p j) = 0 ∧ w814820 v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 w573381
  refine ⟨j, ?_, ?_⟩
  · rw [w049190, ite_eq_right]
    rintro rfl
    exact hj h
  · rwa [w232550, w836425]

theorem w038896 (X : v287062 a) {A : M.Sub Unit}
    (hA : ∀ v ψ, w864331 p 2 v = 0 → w736061 p ψ → ψ v ≠ 0 → w560912.w911999 (X.F v) (X.H ψ) A) {v : v954643 p}
    (w573381 : v ≠ 0) (h : w864331 p 2 v = 0) : w530770 (w560912.v777704 A) (X.F v) = 0 ∧ w530770 (w560912.v777704 A) (X.H (w814820 v)) = 0 := by
  obtain ⟨ψ, hψ, h₁⟩ := w261796 w573381
  obtain ⟨j, hj, h₂⟩ := w817801 w573381 h
  exact ⟨(X.w901310 (.inr (w689043 2)) hA h hψ (h₁ ▸ one_ne_zero)).1,
    (X.w901310 (.inr (w689043 2)) hA hj (w883922 w573381) h₂).2⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : v287062 a₂} (Φ : v996760 X 0)
variable {i : w024512 a a₂} (hΦ : Φ.w767388 i) {z : M.F} (h₀ : w530770 (i.w392085 z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, w864331 p 2 v = 0 → w530770 (i.w392085 z) (X.F v) = 0)
include hΦ h₀ hz
theorem w429186 {n : ℕ} (hn : n ≠ 1) : 0 ≤ w530770 (i.w392085 z) (Φ.H (e p n)) := by
  set g := w121142 p w383107 (w825630 p 0 n) with hg
  have back : a₂.w392085 g (i.w392085 (a.w392085 g⁻¹ z)) = i.w392085 z := by
    rw [← i.w861383, ← w696799.w444935, mul_inv_cancel, w696799.w312175]
  have move : ∀ x, w530770 x (i.w392085 (a.w392085 g⁻¹ z)) = w530770 (i.w392085 z) (a₂.w392085 g x) := fun x => by
    rw [← w909138 a₂ g, back, w044525]
  have h := hΦ.1 (a.w392085 g⁻¹ z) (((w646004 X 0).w584887 _).2 ?_)
  · rw [move, Φ.w985462 _ _ (v107074 0), w951464, Equiv.swap_apply_left, Finset.sum_eq_zero] at h
    · simpa using h
    · intro s _
      rw [move, X.w062493 _ _ (w888454 s)]
      exact hz _ (by simpa using w888454 s) (w398684 hn s)
  · rw [w044525, move, w044525 _ (X.h 0), move, w746815, w898615, h₀, hz _ (v107074 0) (by simp), add_zero]
theorem w221906 : 0 ≤ w530770 (i.w392085 z) Φ.w283160 := by
  have hb : 0 ≤ w530770 Φ.b (i.w392085 z) := Φ.w800454.w609809 <| by
    filter_upwards [eventually_ne_atTop 1] with n hn
    exact (w429186 Φ hΦ h₀ hz hn).trans_eq (w044525 _ _)
  refine le_trans ?_ (w828581 _ _ _)
  rwa [w659468, h₀, mul_zero, add_zero, w044525]

end w357961.w080701.w163986
