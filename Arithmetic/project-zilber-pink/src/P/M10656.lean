module
public import P.M98009
public import P.M24241
public import P.M92491

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w551565
open w357961 w357961.w080701 w903466 v767560 w357961.w080701.w714229

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)}

theorem w535856 {n n' z : M.F} (h : w903466.w478944 n n' z) (h₁ : 0 ≤ w530770 z n) (h₂ : 0 ≤ w530770 z n') :
    w530770 z n = 0 := by
  unfold w903466.w478944 at h; linarith

theorem w882519 {n n' x y : M.F} (hn : w560912.w880964 n n') (hx : w903466.w478944 n n' x) (hy : w903466.w478944 n n' y) :
    w903466.w478944 n n' (x ⊞₂ y) := by
  unfold w903466.w478944 at *
  have h0 : n ⊞₂ n' = 0 := hn
  have h1 := w828581 (x ⊞₂ y) n n'
  rw [h0, w087532] at h1
  have h2 := w828581 n x y
  have h3 := w828581 n' x y
  rw [w044525 n x, w044525 n y, w044525 n (x ⊞₂ y)] at h2
  rw [w044525 n' x, w044525 n' y, w044525 n' (x ⊞₂ y)] at h3
  linarith

theorem w794968 {n n' x : M.F} (hx : w903466.w478944 n n' x) (a : ℝ≥0) : w903466.w478944 n n' (a • x) := by
  unfold w903466.w478944 at *
  rw [w126598, w126598, ← mul_add, hx, mul_zero]


section w209440
variable (B : w052702 p M) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) {y : M.F}
include hγ

theorem v559849 (s : OnePoint (ZMod p)) : ∃ t : OnePoint (ZMod p), t ≠ s := by
  by_cases hs : s = OnePoint.infty
  · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hs]; exact OnePoint.coe_ne_infty 0⟩
  · exact ⟨OnePoint.infty, Ne.symm hs⟩

theorem w352602 {s t : OnePoint (ZMod p)} (h : t ≠ s) : w560912.w880964 (v957874 B γ s) (hyp B γ t) :=
  B.w224517 hγ (w155416 t) (w214073 h)

theorem v010796.w246632 (hy : v010796 B γ y) (s : OnePoint (ZMod p)) : w530770 y (v957874 B γ s) = 0 ∧ w530770 y (hyp B γ s) = 0 := by
  obtain ⟨t, ht⟩ := v559849 hγ s
  have h1 := v010796.w194761 hγ hy ht
  have h2 := v010796.w194761 hγ hy (Ne.symm ht)
  exact ⟨w535856 h1 (hy s).1 (hy t).2,
    by have := w535856 h2 (hy t).1 (hy s).2; unfold w903466.w478944 at h2; linarith⟩

theorem v010796.w554839 (hy : v010796 B γ y) : w530770 y (V B γ) = 0 ∧ w530770 y (V' B γ) = 0 := by
  have w713276 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  obtain ⟨hV, hV'⟩ := w893107 B hγ w713276
  have h1 := w828581 y (v957874 B γ ((0 : ZMod p) : OnePoint (ZMod p))) (v957874 B γ OnePoint.infty)
  have h2 := w828581 y (hyp B γ ((0 : ZMod p) : OnePoint (ZMod p))) (hyp B γ OnePoint.infty)
  rw [← hV] at h1; rw [← hV'] at h2
  have hp := v010796.w770024 hγ hy
  unfold w903466.w478944 at hp
  have a0 := hy ((0 : ZMod p) : OnePoint (ZMod p)); have a1 := hy OnePoint.infty
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]

variable {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F} (hz : ∀ v ∈ N, v010796 B γ (z v))
include hz

theorem w482449 (s u : OnePoint (ZMod p)) : w530770 (v812354 p N z s) (v957874 B γ u) = 0 ∧ w530770 (v812354 p N z s) (hyp B γ u) = 0 ∧
    w530770 (v812354 p N z s) (V B γ) = 0 ∧ w530770 (v812354 p N z s) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := v559849 hγ u
  have hlh : v957874 B γ u ⊞₂ hyp B γ t = 0 := w352602 B hγ ht
  have w477470 : v957874 B γ t ⊞₂ hyp B γ u = 0 := w352602 B hγ (Ne.symm ht)
  have w528567 : V B γ ⊞₂ V' B γ = 0 := w816516 B hγ
  refine ⟨w159237.w814126 hlh (fun v w573381 => ⟨(v010796.w246632 B hγ (hz v w573381) u).1, (v010796.w246632 B hγ (hz v w573381) t).2⟩) s,
    w159237.w814126 ((w661912 _ _).trans w477470) (fun v w573381 => ⟨(v010796.w246632 B hγ (hz v w573381) u).2,
      (v010796.w246632 B hγ (hz v w573381) t).1⟩) s,
    w159237.w814126 w528567 (fun v w573381 => v010796.w554839 B hγ (hz v w573381)) s,
    w159237.w814126 ((w661912 _ _).trans w528567) (fun v w573381 => (v010796.w554839 B hγ (hz v w573381)).symm) s⟩

end w209440


theorem w076782 {n n' : M.F} (hn : w560912.w880964 n n') {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hk : ∀ v ∈ N, w903466.w478944 n n' (z v)) (c : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    v812354 p N (fun v => z v ⊞₂ c v • n) s = v812354 p N z s ⊞₂ (∑ v ∈ N, c v) • n := by
  unfold v812354
  have h := w560388.v819237.w496992 (p := p) (N := N.map (v343061 p)) (z := fun u => z (Function.invFun (v343061 (K := w702044 p) p) u)) hn
    (by intro u hu; obtain ⟨v, w573381, rfl⟩ := Finset.mem_map.1 hu; simpa using hk v w573381)
    (fun u => c (Function.invFun (v343061 (K := w702044 p) p) u)) (v343061 p s)
  rw [h, Finset.sum_map]
  simp

section w651662
variable (B : w052702 p M) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ)
include hγ

theorem w069370 {z : M.F} {u t : OnePoint (ZMod p)} (ht : t ≠ u) (hl : w530770 z (v957874 B γ u) = 0)
    (hh : w530770 z (hyp B γ u) = 0) (hl' : w530770 z (v957874 B γ t) = 0) (hh' : w530770 z (hyp B γ t) = 0) : w530770 z (w803705 B γ u) = 0 := by
  have e1 : 0 ≤ w530770 z (w803705 B γ u) := by
    unfold w803705; rw [w659468]
    have := w828581 z (v957874 B γ u) (hyp B γ u); exact mul_nonneg (by positivity) (by linarith)
  have e2 : 0 ≤ w530770 z (w803705 B γ t) := by
    unfold w803705; rw [w659468]
    have := w828581 z (v957874 B γ t) (hyp B γ t); exact mul_nonneg (by positivity) (by linarith)
  have h0 : w803705 B γ u ⊞₂ w803705 B γ t = 0 := w297946 B hγ (Ne.symm ht)
  have w694113 := w828581 z (w803705 B γ u) (w803705 B γ t)
  rw [h0, w087532] at w694113
  linarith

theorem w218133 (u : OnePoint (ZMod p)) : w530770 (w803705 B γ u) (V B γ) = 0 ∧ w530770 (w803705 B γ u) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := v559849 hγ u
  obtain ⟨hV, hV'⟩ := w893107 B hγ (Ne.symm ht)
  have w484628 := (w770024 B hγ hγ u).1
  unfold w903466.w478944 at w484628
  have w293791 := w133424 B hγ hγ u u
  have w200954 := w184793 B hγ hγ t u
  have w794695 := w184793 B hγ hγ u u
  have w635241 := w184793 B hγ hγ u t
  have w382363 := w076149 B hγ hγ u u
  have w229673 := w076149 B hγ hγ u t
  have w511285 := w133424 B hγ hγ u t
  simp only [if_true, ↓reduceIte, if_neg ht, if_neg (Ne.symm ht)] at w293791 w200954 w794695 w635241 w382363 w229673 w511285
  have a1 : 0 ≤ w530770 (w803705 B γ u) (V B γ) := by
    rw [w044525]; unfold w803705; rw [w659468]
    have w747348 := w828581 (V B γ) (v957874 B γ u) (hyp B γ u)
    have w583709 := w828581 (hyp B γ u) (v957874 B γ u) (v957874 B γ t)
    rw [← hV] at w583709
    have w462446 := w828581 (v957874 B γ u) (v957874 B γ u) (v957874 B γ t)
    rw [← hV] at w462446
    rw [w044525 (V B γ) (v957874 B γ u), w044525 (V B γ) (hyp B γ u)] at w747348
    rw [w044525 (hyp B γ u) (v957874 B γ u), w044525 (hyp B γ u) (v957874 B γ t)] at w583709
    have : 0 ≤ w530770 (V B γ) (v957874 B γ u ⊞₂ hyp B γ u) := by linarith
    exact mul_nonneg (by positivity) this
  have a2 : 0 ≤ w530770 (w803705 B γ u) (V' B γ) := by
    rw [w044525]; unfold w803705; rw [w659468]
    have w747348 := w828581 (V' B γ) (v957874 B γ u) (hyp B γ u)
    have w583709 := w828581 (v957874 B γ u) (hyp B γ u) (hyp B γ t)
    rw [← hV'] at w583709
    have w462446 := w828581 (hyp B γ u) (hyp B γ u) (hyp B γ t)
    rw [← hV'] at w462446
    rw [w044525 (V' B γ) (v957874 B γ u), w044525 (V' B γ) (hyp B γ u)] at w747348
    have : 0 ≤ w530770 (V' B γ) (v957874 B γ u ⊞₂ hyp B γ u) := by linarith
    exact mul_nonneg (by positivity) this
  constructor <;> linarith

end w651662

end w883580.Cone.w551565
