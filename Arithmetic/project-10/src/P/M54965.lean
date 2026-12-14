module

public import P.M06106
public import P.M86121

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w564828
open w903466 v767560 w904492 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X G L P R T T' W : v287062 a} {η : w250134 p M}

structure w470615 (L G : v287062 a) (η : w250134 p M) : Prop where
  fin : η.w106031
  w803044 : w225675 η ^ 2 = w087324 G G / 2
  fib : ∀ s, η.v892529 (v343061 p s) = G.w803705 s
  deg : ∀ Z, v874542 Z L → v957260 Z η = (p - 1) * w087324 L G / 2 - (p + 1) * w219913 Z L G

theorem w635889.w395753 (h : w635889 L G η) : w470615 L G η := ⟨h.fin, h.w803044, h.v892529, fun _ => h.w445574⟩

theorem w470615.smul (h : w470615 L G η) (t : ℝ≥0) : w470615 L (t • G) (t • η) where
  fin := h.fin.smul t
  w803044 := by rw [w889675, mul_pow, h.w803044, w642132]; ring
  fib s := by rw [w628217.w407761, h.fib, w789660]
  deg Z w512847 := by
    have h₁ : w564828.v957260 Z (t • η) = t * w564828.v957260 Z η := w628217.w443476 _ _ _ _
    rw [h₁, h.deg Z w512847, w659325, w305652]
    ring

theorem w686374 (hL : L.w775541) {c : ℝ≥0} (hG : Le G (c • L)) : ∃ η : w250134 p M, w470615 L G η := by
  have hc : c + 1 ≠ 0 := by positivity
  have h₁ : Le G ((c + 1) • L) :=
    hG.trans (w196144 L le_self_add) (w017564 (w628922 hG) _)
  have h₂ := h₁.smul (c + 1)⁻¹
  rw [v942212 hc] at h₂
  obtain ⟨B, hB⟩ := h₂
  obtain ⟨w, hw, -⟩ := w610274 hL
  exact ⟨_, by simpa only [v719605 hc] using (w360774 hw hB OnePoint.infty).w395753.smul (c + 1)⟩

variable [IsAlgClosed K] (hM : M.v296260 = 1)
include hM

theorem w363886 (hR : R.w775541) (hP : P.w775541) (hPR : v874542 P R) {c : ℝ≥0} (hG : Le G (c • R)) :
    (p - 1) * w087324 R G / 2 ≤ w219913 ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, hη⟩ := w686374 hR hG
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  have h₁ := w242273 ((2 / ((p : ℝ≥0) + 1)) • P) hη.fin
  rw [w196176.1 ((w496714 _).trans (hP.w455422 hM)), w087532, hη.deg _ (w915175 hPR _)] at h₁
  have h₂ := w824114 ((p : ℝ≥0) + 1) ((2 / ((p : ℝ≥0) + 1)) • P) R G
  rw [v287062.v464683, mul_div_cancel₀ _ hk] at h₂
  rw [h₂]
  push_cast
  linarith

omit [IsAlgClosed K] hM in
theorem w373116 (hR : R.w775541) (h : v874542 X R) : X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * w219913 X R R +
    2 * ((p + 1) * dist (X.w803705 OnePoint.infty) (R.w803705 OnePoint.infty)) ^ 2 := by
  obtain ⟨w, hw, hw'⟩ := w610274 hR
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have w795580 : ∀ Z : v287062 a, v957260 Z (w482450 R) = (p - 1) * v957260 Z w := fun Z => by
    have h₁ : v957260 Z (((p : ℝ≥0) - 1) • w) = ((p : ℝ≥0) - 1 : ℝ≥0) * v957260 Z w := w628217.w443476 _ _ _ _
    rw [← hw', h₁, NNReal.coe_sub hp]
    simp
  have h₁ := v888235 h
  rw [w795580, w795580, hw.w445574 h, hw.w445574 R.w863753, w695699 (Le.v419109 R) R.w863753 R.w863753] at h₁
  linarith

section w710782
variable (hc : v874542 T T') (hW : w499469 (((p : ℝ≥0) + 1) • G) T' W) (hW' : w499469 ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM

theorem w985190 : v874542 G T ∧ v874542 G T' := by
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  exact ⟨w515240 hk (hW.symm.w748853 hc.symm (w110205 hW')), w515240 hk hW.1⟩

omit hc in
theorem w579837 {Z : v287062 a} (hG : v874542 G Z) (hL : v874542 L Z) (hT : v874542 T Z) (hT' : v874542 T' Z) :
    (p + 1) * w087324 G Z + w087324 T' Z = 2 * w087324 L Z + w087324 T Z := by
  have h₁ := hW.w087324 (w915175 hG _) hT'
  have h₂ := hW'.w087324 (w915175 hL _) hT
  rw [w286814] at h₁ h₂
  push_cast at h₁ h₂
  linarith
end w710782

theorem w896316 (hL : L.w775541) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {c : ℝ≥0} (hT : Le T (c • L))
    (hT' : Le T' (c • L)) (hc : v874542 T T') (h0 : w087324 T T' = 0) (hW : w499469 (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : w499469 ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (v343061 p s) = T.w803705 s ⊞₂ T'.w803705 s := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨w232560, w295166⟩ := w985190 hc hW hW'
  have w932139 := h₁.v670676
  have w420806 := (w628922 hT).symm
  have w348288 := (w628922 hT').symm
  have w659517 := w579837 hW hW' G.w863753 w932139.symm w232560.symm w295166.symm
  have eL := w579837 hW hW' w932139 L.w863753 w420806.symm w348288.symm
  have eT := w579837 hW hW' w232560 w420806 T.w863753 hc.symm
  have w956284 := w579837 hW hW' w295166 w348288 hc T'.w863753
  rw [w902473 T' T, h0] at eT
  rw [h0] at w956284
  obtain ⟨ξ, hξ⟩ := w686374 hL hT
  have w173161 : v957260 G ξ = w087324 T T / 2 := by
    rw [hξ.deg G w932139, w340639, w695699 h₁ w232560 w420806]
    linarith
  have hL' : ((p : ℝ≥0)⁻¹ • L).w775541 := by simpa only [zpow_neg_one] using hL.w676281 hM (-1)
  have h₂' : Le ((p : ℝ≥0)⁻¹ • L) G := by simpa only [v942212 hp] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨w005195, w474137⟩ := w686374 (G := T') (c := c * p) hL' (by rwa [← v287062.v464683, v719605 hp])
  have w048414 : v957260 G w005195 = w087324 T' T' / 2 := by
    rw [w474137.deg G h₂'.v670676.symm, w695699 h₂' (w915175 w348288 _) w295166, w286814]
    have : w087324 T' T' = 2 * w087324 L T' - (p + 1) * w087324 G T' := by linarith
    rw [this]
    push_cast
    field_simp
    ring
  have w795580 : v957260 G ξ + v957260 G w005195 ≤ v957260 G (ξ ⊞₂ w005195) := w628217.w661804 _ _ hξ.fin w474137.fin
  have hip : w530770 ξ w005195 ≤ 0 := by
    simpa only [hξ.fib, w474137.fib, w277874 hc, h0, zero_div] using w628217.w024730 ξ w005195 (v343061 p s)
  have w254702 := w909958 ξ w005195
  rw [hξ.w803044, w474137.w803044] at w254702
  have hS : G.S ^ 2 ≤ w087324 T T / 2 + w087324 T' T' / 2 := by
    have h₃ : G.S ^ 2 ≤ w938749 G L ^ 2 := pow_le_pow_left₀ (w603083 _) (w702726 hM G hL) 2
    rw [w621962 w932139, ← w946482, ← w946482] at h₃
    rw [w902473 T' G, w902473 L G, w902473 T G] at w659517
    rw [w902473 T' L, w902473 T L] at eL
    nlinarith
  have hh : ξ ⊞₂ w005195 = w482450 G := (w580493 G).v561332 (hξ.fin.box w474137.fin) (by
    change _ ≤ 2 * v957260 G (ξ ⊞₂ w005195) - _
    rw [w496714]
    linarith)
  have w877999 : 0 ≤ w530770 ξ w005195 := by
    rw [hh, w367379] at w795580
    rw [hh, w496714] at w254702
    linarith
  rw [← w406790, ← hh, w628217.w649441, hξ.fib, w474137.fib]
  rwa [hξ.fib, w474137.fib, w277874 hc, h0, zero_div]

end w357961.w080701.w564828
