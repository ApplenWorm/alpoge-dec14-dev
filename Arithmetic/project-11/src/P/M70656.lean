import P.M60317
import P.M40161
import P.M44023

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)

namespace v235887
variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : v235887 K dep τ)

theorem w741171 (h : K.w919035) (hs : w554842 K dep τ) (N : ℕ)
    (s t : w036615 dep → ℝ≥0) (y : A.M.F) (hN : 0 < N) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hy : K.w876224 a.frame ((N : ℝ≥0) • G.wt dep s t) y (N * K.w717789 50) 10 (K.Q ^ 10)) :
    N * (K.w557612 a.w683768 (G.wt dep s t) - 3 * K.w717789 9 * K.w014017 * K.J) ≤
      d.D y := by
  have w169087 := a.w464261 N s t y hN hst hy
  have w305054 : v288354.w836350 K.level a.frame y (N * K.w717789 50) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    simpa using hy.w130928 h
  have htop := a.top y _ (hy.1.w921159 h le_rfl)
    (mul_nonneg N.cast_nonneg (h.w978070 50).le) w305054
  unfold w620020.w680012 at htop
  have w887369 := (w444176.w977628 (Z' := a.frame) h 1 a.w024166 (fun α => (a.size α).2)
    (w525460 h hs).2.2).2.1
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.w811410 (show 10 < 59 by norm_num)
    omega
  have w254702 := (abs_le.1 (hy.w890664 h w887369 hy le_rfl le_rfl hc).2.2.1).2
  have hgd := (w255425 h hs N s t hst).1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w513829 := h.w705503
  have w605702 := h.w416030
  have hP : 0 ≤ (N : ℝ) * K.J * K.w014017 := by positivity
  have w089285 : K.Q * K.w717789 10 = K.w717789 9 := h.w716782 9
  have w778871 := h.w257874 (a := 11) (i := 39) (j := 50) rfl
  have w852873 : K.w717789 50 ≤ K.w014017 := h.w216088 (Nat.zero_le 50) |>.trans_eq
    K.w346492
  have w564439 := h.w057182 (show 9 < 10 by norm_num)
  have w773800 := h.w057182 (show 9 < 39 by norm_num)
  have w785064 := h.w057182 (show 9 < 40 by norm_num)
  have w109661 := h.w978070 10
  have w383774 := h.w978070 40
  have a1 : K.w717789 10 * K.J * w225675 y.w219048 ≤
      9 / 10 * K.w717789 9 * (N * K.J * K.w014017) +
        K.w717789 10 * (N * K.J * K.w014017) :=
    calc K.w717789 10 * K.J * w225675 y.w219048
        ≤ K.w717789 10 * K.J * (N * (9 / 10 * K.Q * K.w014017) + N * K.w014017) := by
          gcongr
          linarith [mul_le_mul_of_nonneg_left w852873 (N.cast_nonneg (α := ℝ))]
      _ = 9 / 10 * (K.Q * K.w717789 10) * (N * K.J * K.w014017) +
          K.w717789 10 * (N * K.J * K.w014017) := by ring
      _ = _ := by rw [w089285]
  have a2 : (K.Q : ℝ) ^ 11 * K.w014017 * K.J * (N * K.w717789 50) =
      K.w717789 39 * (N * K.J * K.w014017) := by
    rw [← w778871]; ring
  have a3 : K.w717789 40 * K.J ≤ K.w717789 40 * (N * K.J * K.w014017) :=
    mul_le_mul_of_nonneg_left (by nlinarith [one_le_mul_of_one_le_of_one_le hN1 w605702]) w383774.le
  nlinarith [mul_le_mul_of_nonneg_right w564439 hP, mul_le_mul_of_nonneg_right w773800 hP,
    mul_le_mul_of_nonneg_right w785064 hP, mul_nonneg (h.w978070 9).le hP]

theorem w660632 (h : K.w919035) (hs : w554842 K dep τ)
    (w : w536022 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ)
    (hx : K.w876224 a.frame w x (K.w717789 60) 100 1) (hn : w225675 x.w219048 ≤ K.Q * K.w014017)
    (hD : w620020.w680012 d a.q a.Λ x ≤ 2 * K.w717789 9 * K.w014017 * K.J) :
    ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.w717789 4 ∧
      -(K.w717789 4 * K.J) ≤ w620020.w653858 d a.q a.Λ (x.step l) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, w546358, hComp⟩ :=
    v288354.w819794 w776761 w464206 w982958.w485728
  obtain ⟨w649543, hL2, w445726, w072143⟩ := h.w096356
  set L : ℕ := ⌈K.w717789 4⌉₊
  obtain ⟨hfin, w833458, w252782⟩ := hx.1
  obtain ⟨hrf, w573582, w288570, hrn, -, c, hc1, w009678, w469651⟩ :=
    w620020.w805959.w299195 A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.w907786 hfin w833458 w445726
  set r := w875043.w433116 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr : K.w113098 2 r :=
    ⟨hrf, w573582.mono (by omega), by push_cast at w252782 ⊢; linarith [h.w578368]⟩
  have w305054 : v288354.w836350 K.level a.frame r (K.w717789 60) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine w546358 K.level a.frame r _ _ _ _ _ _ (hComp K.level a.frame x _ _ _ _
      (w875043.w493508 _ _) (w875043.w926925 _ _) (hx.w130928 h)) le_rfl ?_ ?_
    · push_cast; linarith [h.w987722.1]
    · push_cast; nlinarith [h.w837146, h.w429866 10]
  have htop := a.top r _ (hr.w921159 h
    (le_trans (by norm_num) (h.w118401.trans (Nat.le_self_pow (by norm_num) _))))
    (h.w978070 60).le w305054
  have w513829 := h.w705503
  have w605702 := h.w416030
  have hP : 0 ≤ K.w014017 * K.J := by positivity
  have w089285 : K.Q * K.w717789 10 = K.w717789 9 := h.w716782 9
  have w861758 := h.w257874 (a := 11) (i := 49) (j := 60) rfl
  have w734877 : K.w717789 4 * K.w717789 4 = K.w717789 8 * K.w014017 :=
    K.w545562 4 4
  have t1 : K.w717789 10 * K.J * w225675 r.w219048 ≤ K.w717789 9 * (K.w014017 * K.J) :=
    calc K.w717789 10 * K.J * w225675 r.w219048 ≤ K.w717789 10 * K.J * (K.Q * K.w014017) := by
          gcongr
          · exact mul_nonneg (h.w978070 10).le w513829.le
          · exact hrn.trans hn
      _ = K.w717789 9 * (K.w014017 * K.J) := by rw [← w089285]; ring
  have t2 : (K.Q : ℝ) ^ 11 * K.w014017 * K.J * K.w717789 60 =
      K.w717789 49 * (K.w014017 * K.J) := by
    rw [← w861758]; ring
  have w823203 : K.w717789 40 * K.J ≤ K.w717789 40 * (K.w014017 * K.J) := by
    nlinarith [mul_le_mul_of_nonneg_left w605702 (mul_nonneg (h.w978070 40).le w513829.le)]
  have w748634 := mul_le_mul_of_nonneg_right (h.w057182 (show 9 < 49 by norm_num)) hP
  have w874698 := mul_le_mul_of_nonneg_right (h.w057182 (show 9 < 40 by norm_num)) hP
  have w673434 := mul_le_mul_of_nonneg_right (h.w057182 (show 8 < 9 by norm_num)) hP
  refine ⟨c, ?_, ?_, ?_⟩
  · have : (⌊b⌋ : ℝ) + 1 ≤ c := by exact_mod_cast hc1
    linarith [Int.lt_floor_add_one b]
  · have : (c : ℝ) ≤ ⌊b⌋ + L := by exact_mod_cast w009678
    linarith [Int.floor_le b]
  · by_contra hlt
    push Not at hlt
    have w262360 : (0 : ℝ) < L := by exact_mod_cast w445726
    have h1 : (L : ℝ) * w620020.w653858 d a.q a.Λ (x.step c) ≤ -(K.w717789 8 * (K.w014017
        * K.J)) :=
      calc (L : ℝ) * w620020.w653858 d a.q a.Λ (x.step c) ≤ L * -(K.w717789 4 * K.J) :=
          by gcongr
        _ ≤ K.w717789 4 * -(K.w717789 4 * K.J) :=
          mul_le_mul_of_nonpos_right w649543 (by nlinarith [h.w978070 4])
        _ = -(K.w717789 4 * K.w717789 4 * K.J) := by ring
        _ = _ := by rw [w734877]; ring
    unfold w620020.w680012 at htop hD w469651
    linarith [mul_pos (h.w978070 9) (mul_pos h.w355061 w513829)]

private theorem v153612 (h : K.w141924) (hs : w554842 K dep τ) (s t : w036615 dep → ℝ≥0) :
    ∃ y : A.M.F, A.w152852 y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.w077889 y ∧
      K.w876224 a.frame (G.wt dep s t) y (K.w717789 60) 100 1 ∧
      d.D y ≤ K.w557612 a.w683768 (G.wt dep s t) + K.w717789 60 * K.w014017 * K.J ∧
      w225675 y.w219048 ≤ K.Q * K.w014017 ∧
      w620020.w680012 d a.q a.Λ y ≤ 2 * K.w717789 9 * K.w014017 * K.J) := by
  have hK := h.w322204
  by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
  swap
  · exact ⟨0, (w444176.w434151 hK).1, fun h' => absurd h' hst⟩
  have hw := w255425 hK hs 1 s t hst
  have w749115 : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have := hK.w473987 (show 1 < 28 by norm_num)
    rw [pow_one] at this
    linarith [hw.2, hK.w955518]
  have hcard := (w525460 hK hs).2.2
  obtain ⟨y, w181829, hy, hD⟩ := h.w566949 a.frame a.w683768 (G.wt dep s t)
    (fun α => ⟨(a.size α).1, w776761.2.1 a.frame a.w683768 0 a.w024166 α⟩) hcard w749115
  have w887369 := (w444176.w977628 (Z' := a.frame) hK 1 a.w024166 (fun α => (a.size α).2)
    hcard).2.1
  have hc : 1 + 1 ≤ K.Q ^ 59 := by
    have := hK.w811410 (show 0 < 59 by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have w254702 := (abs_le.1 (hy.w890664 hK w887369 hy (by norm_num) (by norm_num) hc).2.2.1).2
  have hgd : w982958.w530450 K.level (G.wt dep s t) 0 ≤ 9 / 10 * K.Q * K.w014017 :=
      by simpa using hw.1
  have hy' : K.w876224 a.frame (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.w717789 50) 10
      (K.Q ^ 10) := by
    simpa using hy.mono hK (hK.w216088 (show 50 ≤ 60 by norm_num)) (by norm_num)
      (hK.w037240 10)
  have w169087 := a.w464261 1 s t y one_pos hst hy'
  simp only [Nat.cast_one, one_mul] at w169087
  have w474264 : K.w717789 60 ≤ K.w014017 :=
    (hK.w216088 (Nat.zero_le 60)).trans_eq K.w346492
  have w773342 : K.w717789 60 * K.w014017 * K.J ≤ K.w717789 9 * K.w014017 * K.J := by
    gcongr
    · exact hK.w705503.le
    · exact hK.w355061.le
    · exact hK.w216088 (by norm_num)
  refine ⟨y, hy.1.1, fun _ => ⟨w181829, hy, hD, ?_, ?_⟩⟩
  · nlinarith [hK.w768790, hK.w355061]
  · unfold w620020.w680012
    linarith

theorem w154611 (h : K.w141924) (hs : w554842 K dep τ) : Nonempty a.v295377 := by
  choose x hxf hxr using a.v153612 h hs
  have hl : ∀ s t (b : ℝ), ∃ l : ℤ, b * K.w338779 ≤ l ∧
      l ≤ b * K.w338779 + 2 * K.w717789 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.w717789 4 * K.J) ≤ w620020.w653858 d a.q a.Λ ((x s
          t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hy, -, hn, hD⟩ := hxr s t hst
      obtain ⟨l, hl⟩ := a.w660632 h.w322204 hs _ _ (b * K.w338779) hy hn hD
      exact ⟨l, hl.1, hl.2.1, fun _ => hl.2.2⟩
    · refine ⟨⌈b * K.w338779⌉, Int.le_ceil _, ?_, fun h' => absurd h' hst⟩
      linarith [Int.ceil_lt_add_one (b * K.w338779),
        h.w322204.w823120 (show 4 ≤ 60 by norm_num)]
  choose level w237612 w547682 w985800 using hl
  exact ⟨⟨x, level, hxf, hxr, fun s t b => ⟨w237612 s t b, w547682 s t b⟩, w985800⟩⟩

end v235887

end w403962.w816080
