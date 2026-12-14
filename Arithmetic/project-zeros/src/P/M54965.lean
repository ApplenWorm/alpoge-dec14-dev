module

public import P.M06106
public import P.M86121

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w564828
open w903466 v767560 w904492 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X G L P R T T' W : v287062 a} {η : w250134 p M}

structure w470615 (L G : v287062 a) (η : w250134 p M) : Prop where
  fin : η.w106031
  w803044 : w225675 η ^ 2 = w087324 G G / 2
  fib : ∀ s, η.v892529 (v343061 p s) = G.w803705 s
  deg : ∀ Z, v874542 Z L → v957260 Z η = (p - 1) * w087324 L G / 2 - (p + 1) * w219913 Z L G

theorem w635889.w395753 (h : w635889 L G η) : w470615 L G η :=
  ⟨h.fin, h.w803044, h.v892529, fun _ w512847 => h.w445574 w512847⟩

theorem w470615.smul (h : w470615 L G η) (t : ℝ≥0) : w470615 L (t • G) (t • η) where
  fin := h.fin.smul t
  w803044 := by rw [w889675, w642132, mul_pow, h.w803044]; ring
  fib s := by rw [w628217.w407761, h.fib, w789660]
  deg Z w512847 := by
    rw [show w564828.v957260 Z (t • η) = t * w564828.v957260 Z η from w628217.w443476 _ _ _ _, h.deg Z w512847,
      w659325, w305652]
    ring

theorem w686374 (hL : L.w775541) {c : ℝ≥0} (hG : Le G (c • L)) :
    ∃ η : w250134 p M, w470615 L G η := by
  obtain ⟨w, hw, -⟩ := w610274 hL
  have hc : c + 1 ≠ 0 := by positivity
  obtain ⟨B, hB⟩ : Le ((c + 1)⁻¹ • G) L := by
    have := w017564 (w628922 hG) (c + 1)
    simpa only [v287062.v464683, inv_mul_cancel₀ hc, v287062.v660773] using
      (hG.trans (w196144 L (by simp : c ≤ c + 1)) this).smul (c + 1)⁻¹
  have := ((w360774 hw hB OnePoint.infty).w395753).smul (c + 1)
  exact ⟨_, by rwa [v719605 hc] at this⟩

variable [IsAlgClosed K] (hM : M.v296260 = 1)
include hM

theorem w363886 (hR : R.w775541) (hP : P.w775541) (hPR : v874542 P R) {c : ℝ≥0}
    (hG : Le G (c • R)) :
    (p - 1) * w087324 R G / 2 ≤ w219913 ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, hη⟩ := w686374 hR hG
  set Q := (2 / ((p : ℝ≥0) + 1)) • P
  have hip := (abs_le.mp (w248048 η (w482450 Q))).2
  rw [w496714, hP.w455422 hM, mul_zero] at hip
  have hQ : (2 : ℝ≥0) • P = ((p : ℝ≥0) + 1) • Q := by
    rw [v287062.v464683, mul_div_cancel₀ _ (by positivity)]
  rw [hQ, w824114]
  push_cast
  linarith [hη.deg Q (w915175 hPR _), w242273 Q hη.fin]

omit [IsAlgClosed K] hM in
theorem w373116 (hR : R.w775541) (h : v874542 X R) :
    X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * w219913 X R R +
      2 * ((p + 1) * dist (X.w803705 OnePoint.infty) (R.w803705 OnePoint.infty)) ^ 2 := by
  obtain ⟨w, hw, w459568⟩ := w610274 hR
  have hd : ∀ Z : v287062 a, w564828.v957260 Z (w482450 R) = ((p : ℝ) - 1) * w564828.v957260 Z w := fun Z => by
    rw [← w459568, show w564828.v957260 Z (((p : ℝ≥0) - 1) • w) = _ from w628217.w443476 _ _ _ _]
    simp [NNReal.coe_sub (Nat.one_le_cast.2 (Fact.out : p.Prime).pos), w564828.v957260]
  have h0 : w219913 R R R = 0 := by simpa [v287062.v660773] using w163383 R.w863753 1 1
  have he := v888235 h
  rw [hd, hd, hw.w445574 h, hw.w445574 R.w863753, h0] at he
  linear_combination he

section w710782
variable (hc : v874542 T T') (hW : w499469 (((p : ℝ≥0) + 1) • G) T' W)
  (hW' : w499469 ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM

theorem w985190 : v874542 G T ∧ v874542 G T' := by
  have hp : ((p : ℝ≥0) + 1) ≠ 0 := by positivity
  exact ⟨w515240 hp (hW.symm.w748853 hc.symm (w110205 hW')),
    w515240 hp hW.1⟩

omit hc in
theorem w579837 {Z : v287062 a} (hG : v874542 G Z) (hL : v874542 L Z) (hT : v874542 T Z)
    (hT' : v874542 T' Z) :
    (p + 1) * w087324 G Z + w087324 T' Z = 2 * w087324 L Z + w087324 T Z := by
  have h₁ := hW.w087324 (w915175 hG _) hT'
  have h₂ := hW'.w087324 (w915175 hL _) hT
  rw [w286814] at h₁ h₂
  push_cast at h₁ h₂
  linarith

end w710782

theorem w896316 (hL : L.w775541) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {c : ℝ≥0}
    (hT : Le T (c • L)) (hT' : Le T' (c • L)) (hc : v874542 T T') (h0 : w087324 T T' = 0)
    (hW : w499469 (((p : ℝ≥0) + 1) • G) T' W) (hW' : w499469 ((2 : ℝ≥0) • L) T W) (s) :
    G.star 1 (v343061 p s) = T.w803705 s ⊞₂ T'.w803705 s := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨w232560, w295166⟩ := w985190 hc hW hW'
  obtain ⟨w932139, w762939, w252204⟩ :=
    And.intro h₁.v670676 (And.intro (w628922 hT) (w628922 hT'))
  have w659517 := w579837 hW hW' G.w863753 w932139.symm w232560.symm w295166.symm
  have eL := w579837 hW hW' w932139 L.w863753 w762939 w252204
  have eT := w579837 hW hW' w232560 w762939.symm T.w863753 hc.symm
  have w956284 := w579837 hW hW' w295166 w252204.symm hc T'.w863753
  rw [w902473 T' G, w902473 L G, w902473 T G] at w659517
  rw [w902473 T' L, w902473 T L] at eL
  rw [w902473 T' T, h0] at eT
  rw [h0] at w956284
  obtain ⟨ξ, hξ⟩ := w686374 hL hT
  have w173161 : w564828.v957260 G ξ = w087324 T T / 2 := by
    rw [hξ.deg G w932139, w340639, w695699 h₁ w232560 w762939.symm]
    linear_combination eT / 2
  have hL' : Le ((p : ℝ≥0)⁻¹ • L) G := by
    simpa only [v287062.v464683, inv_mul_cancel₀ hp0, v287062.v660773] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨w005195, w474137⟩ := w686374 (L := (p : ℝ≥0)⁻¹ • L)
    (by simpa [zpow_neg_one] using hL.w676281 hM (-1)) (c := c * p)
    (by rwa [v287062.v464683, mul_assoc, mul_inv_cancel₀ hp0, mul_one])
  have iL : w087324 L T' = p * w087324 ((p : ℝ≥0)⁻¹ • L) T' := by
    rw [w286814, ← mul_assoc]; push_cast
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), one_mul]
  have w048414 : w564828.v957260 G w005195 = w087324 T' T' / 2 := by
    rw [w474137.deg G hL'.v670676.symm, w695699 hL' (w915175 w252204.symm _) w295166]
    linear_combination -w956284 / 2 - iL
  have hf : w530770 (ξ.v892529 (v343061 p s)) (w005195.v892529 (v343061 p s)) = 0 := by
    rw [hξ.fib, w474137.fib, w277874 hc, h0, zero_div]
  have hS : w225675 (w482450 G) ^ 2 ≤ w938749 G L ^ 2 := by
    rw [w496714]; exact pow_le_pow_left₀ (w603083 _) (w702726 hM G hL) 2
  have hg := w621962 w932139
  rw [← w946482, ← w946482] at hg
  have hg' : w938749 G L ^ 2 = w087324 T T / 2 + w087324 T' T' / 2 := by
    linear_combination hg + ((p + 1) * w659517 - 2 * eL + eT - w956284) / 2
  have hn := w909958 ξ w005195
  rw [hξ.w803044, w474137.w803044] at hn
  have hD : w564828.v957260 G ξ + w564828.v957260 G w005195 ≤ w564828.v957260 G (ξ ⊞₂ w005195) :=
    w628217.w661804 _ _ hξ.fin w474137.fin
  have hi := w628217.w024730 ξ w005195 (v343061 p s)
  have heq : ξ ⊞₂ w005195 = w482450 G := (w580493 G).v561332 (hξ.fin.box w474137.fin) (by
    change w225675 (w482450 G) ^ 2 ≤ 2 * w564828.v957260 G (ξ ⊞₂ w005195) - w225675 (ξ ⊞₂ w005195) ^ 2
    linarith)
  have hd := w367379 G
  rw [← w496714, ← heq] at hd
  rw [← w406790, ← heq, w628217.w649441 ξ w005195 (v343061 p s) (by linarith), hξ.fib, w474137.fib]

end w357961.w080701.w564828
