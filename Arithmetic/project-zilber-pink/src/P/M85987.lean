module

public import P.M97127
import P.M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w163986
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : w322504.{0} K} {a : w696799 (w921064 p) M}
  {a₂ : w696799 (w921064 p) N}
open v287062 w830403

theorem w398684 {n : ℕ} (hn : n ≠ 1) (s : OnePoint (ZMod p)) :
    w864331 p 2 ((w121142 p w383107 (w825630 p 0 n)).1 (w924615 s)) = 0 := by
  have h₁ : (w121142 p w383107 (w825630 p 0 n)).1 (e p 1) = e p (n + 1) := by
    simpa using w364255 w383107 (w825630 p 0 n) (e p 0)
  induction s using OnePoint.rec <;>
    simp [w924615, h₁, w829897 w383107 _ w801631, show (2 : ℕ) ≠ n + 1 by omega]

theorem w817801 {v : v954643 p} (w573381 : v ≠ 0) (h : w864331 p 2 v = 0) :
    ∃ j, w864331 p 2 (e p j) = 0 ∧ w814820 v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 w573381
  refine ⟨j, ?_, by rwa [w232550, w836425]⟩
  rw [w049190, ite_eq_right_iff]
  rintro rfl
  exact absurd h hj

theorem w038896 (X : v287062 a) {A : M.Sub Unit}
    (hA : ∀ v ψ, w864331 p 2 v = 0 → w736061 p ψ → ψ v ≠ 0 → w560912.w911999 (X.F v) (X.H ψ) A)
    {v : v954643 p} (w573381 : v ≠ 0) (h : w864331 p 2 v = 0) :
    w530770 (w560912.v777704 A) (X.F v) = 0 ∧ w530770 (w560912.v777704 A) (X.H (w814820 v)) = 0 := by
  obtain ⟨j, hj2, hj⟩ := w817801 w573381 h
  have w173450 : w864331 p j v ≠ 0 := by rwa [w232550, w836425] at hj
  exact ⟨(X.w901310 (.inr (w689043 2)) hA h (w689043 j) w173450).1,
    (X.w901310 (.inr (w689043 2)) hA hj2 (w883922 w573381) hj).2⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : v287062 a₂}
  (Φ : v996760 X 0)
variable {i : w024512 a a₂} (hΦ : Φ.w767388 i) {z : M.F} (h₀ : w530770 (i.w392085 z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, w864331 p 2 v = 0 → w530770 (i.w392085 z) (X.F v) = 0)
include hΦ h₀ hz
theorem w429186 {n : ℕ} (hn : n ≠ 1) : 0 ≤ w530770 (i.w392085 z) (Φ.H (e p n)) := by
  set g := w121142 p w383107 (w825630 p 0 n)
  have back : a₂.w392085 g (i.w392085 (a.w392085 g⁻¹ z)) = i.w392085 z := by
    rw [i.w861383, ← w696799.w444935, mul_inv_cancel, w696799.w312175]
  have w804380 : ∀ v ≠ 0, w530770 (i.w392085 (a.w392085 g⁻¹ z)) (X.F v) = w530770 (i.w392085 z) (X.F (g.1 v)) :=
    fun v w573381 => by rw [← back, ← X.w062493 _ _ w573381, w909138]
  have hf := w804380 _ (v107074 0)
  rw [w829897 w383107 _ w801631, hz _ (v107074 0) (by simp)] at hf
  have hh : w530770 (i.w392085 (a.w392085 g⁻¹ z)) (X.h 0) = 0 := by rw [← w909138 a₂ g, back, w898615, h₀]
  have pos := hΦ.1 _ ((w646004 X 0).w943628 (by rw [hf, hh, add_zero]))
  rw [Finset.sum_eq_zero fun s _ => by
    rw [w044525, w804380 _ (w888454 s)]
    exact hz _ ((LinearEquiv.map_ne_zero_iff _).2 (w888454 s)) (w398684 hn s)] at pos
  rw [← Equiv.swap_apply_left 0 n, ← w951464, ← Φ.w985462 _ _ (v107074 0), ← back, w909138, w044525]
  simpa using pos
theorem w221906 : 0 ≤ w530770 (i.w392085 z) Φ.w283160 := by
  have hb : 0 ≤ w530770 Φ.b (i.w392085 z) := Φ.w800454.w609809 ((eventually_gt_atTop 1).mono fun n hn =>
    w044525 (i.w392085 z) _ ▸ w429186 Φ hΦ h₀ hz hn.ne')
  have := w828581 (i.w392085 z) Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [w659468, h₀, mul_zero, w044525 (i.w392085 z)] at this
  rw [v996760.w283160]
  linarith

end w357961.w080701.w163986
