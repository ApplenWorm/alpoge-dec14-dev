import P.M93290
import P.M95182

open scoped NNReal
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466

section
variable {A : v746865} {d : v622112 A}

private theorem w211319 (U : A.M.Sub Unit) : w904492.w327685 (w560912.v777704 U : A.M.F) 1 := by
  refine ⟨fun a => ?_, w560912.w810909 U (by norm_num),
    w560912.w768250 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_nonpos
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [w560912.w340612, h₀, h₁]

private theorem w064011 (N : ℕ) (y : A.M.F) :
    d.D ((N : ℝ≥0) • y) = N * d.D y := by
  simpa using d.w179796 (N : ℝ≥0) 0 y

private theorem w554484 {y : A.M.F} {R : ℕ} (w971534 : A.w152852 y) (hy : w904492.w327685 y R)
    (l : ℤ) : -d.deg (y.step l) ≤ d.D y := by
  have hsum := d.w431786 (v746865.v001272.triv A) w971534 hy
  simp only [d.w115126, d.w772610] at hsum
  have nonneg : ∀ i : ℤ, 0 ≤ -d.deg (y.step i) := fun i => neg_nonneg.2 (d.nonpos _ (w971534.2 _))
  rw [hsum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (fun i _ => nonneg i) hl
  · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun i _ => nonneg i)
    rcases le_or_gt l (-(R : ℤ)) with hle | hgt
    · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
      rw [hy.2.1, top_le_iff] at mono
      rw [mono, d.w379882, neg_zero]
    · have hR : (R : ℤ) + 1 ≤ l := by
        by_contra hc
        exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
      have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
      rw [hy.2.2, le_bot_iff] at mono
      rw [mono, d.w978364, neg_zero]

private theorem w998528 {C : ℝ} (hC : d.w292158 C) {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w904492.w327685 y R) (hz : w904492.w327685 z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  simpa only [d.w115126] using d.w659418 (v746865.v001272.triv A) hC one_pos
    (by exact_mod_cast hR) w971534 w001209 (w438137.2 hy) (w438137.2 hz)

end

namespace w444176
variable {A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n}

namespace w919035
variable (h : K.w919035)
include h

private theorem w152427 :
    K.level.w888671 * K.level.w128037 * Real.log (2 * K.level.w128037 / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.level.w888671 := K.level.w872210.nonneg
  have w588463 : (1 : ℝ) ≤ K.level.w128037 := by exact_mod_cast K.level.w366885
  have w553964 : Real.log (2 * K.level.w128037 / 1) ≤ 2 * K.level.w128037 := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc K.level.w888671 * K.level.w128037 * Real.log (2 * K.level.w128037 / 1)
      ≤ K.level.w888671 * K.level.w128037 * (2 * K.level.w128037) := by gcongr
    _ = 2 * K.level.w888671 * (K.level.w128037 : ℝ) ^ 2 := by ring
    _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.w194281
    _ ≤ K.J := div_le_self h.w705503.le (h.w429866 60)
    _ ≤ K.D₀ := h.low.2.2.1

private theorem w150979 {y : A.M.F} {c : ℕ} (hy : w904492.w327685 y (c * K.ρ))
    (hc : c ≤ K.Q ^ 60) : w904492.w327685 y K.level.w128037 :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

private theorem w525681 {c : ℝ} {i : ℕ} (hc : c ≤ (K.Q : ℝ) ^ i) :
    c * K.D₀ ≤ (K.Q : ℝ) ^ i * K.ρ * K.D₀ := by
  have w288486 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.w886673
  exact mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right (h.w108856 i).le w288486))
    h.w578368.le

private theorem w068026 {i j : ℕ} (hij : i ≤ j) :
    (K.Q : ℝ) ^ i * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ j * K.ρ * K.D₀ := by
  have := h.w578368
  gcongr
  exact h.w521076

end w919035

theorem w113098.low (h : K.w919035) {c : ℕ} {y : A.M.F} (hy : K.w113098 c y)
    (hc : c ≤ K.Q ^ 60) : K.level.w623600 y :=
  ⟨hy.1, h.w150979 hy.2.1 hc,
    hy.2.2.trans ((h.w525681 (by exact_mod_cast hc)).trans h.low.2.1)⟩

theorem w113098.w921159 (h : K.w919035) {c : ℕ} {y : A.M.F} (hy : K.w113098 c y)
    (hc : c ≤ K.Q ^ 10) : K.w410513 y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (h.w525681 (by exact_mod_cast hc))⟩

theorem w410513.low (h : K.w919035) {y : A.M.F} (hy : K.w410513 y) : K.level.w623600 y :=
  ⟨hy.1, h.w150979 hy.2.1 (Nat.pow_le_pow_right (by have := h.w118401; omega) (by norm_num)),
    hy.2.2.trans ((h.w068026 (by norm_num : 10 ≤ 60)).trans h.low.2.1)⟩

theorem w113098.mono (h : K.w919035) {c c' : ℕ} {y : A.M.F} (hy : K.w113098 c y)
    (hc : c ≤ c') : K.w113098 c' y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.w578368.le)⟩

theorem w480140 (g : w354531) {y : A.M.F} (hy : A.w152852 y) : d.D (g • y) = d.D y :=
  d.w316874 g hy

theorem w969131 (g : w354531) {y : A.M.F} (hy : A.w152852 y) : w225675 (g • y).w219048 = w225675 y.w219048 :=
  w010284.w225110 g y

theorem w113098.smul (h : K.w919035) (g : w354531) {c : ℕ} {y : A.M.F} (hy : K.w113098 c y) :
    K.w113098 c (g • y) :=
  ⟨hy.1.v481252 g, w352097.w028290 hy.2.1 g, (d.w316874 g hy.1).trans_le hy.2.2⟩

theorem w077889.smul (h : K.w919035) (g : w354531) {y : A.M.F} (hf : A.w152852 y) (hy : K.w077889 y) :
    K.w077889 (g • y) :=
  ⟨w352097.w028290 hy.1 g, (d.w316874 g hf).trans_le hy.2⟩

theorem w410513.smul (h : K.w919035) (g : w354531) {y : A.M.F} (hy : K.w410513 y) :
    K.w410513 (g • y) :=
  ⟨hy.1.v481252 g, w352097.w028290 hy.2.1 g, (d.w316874 g hy.1).trans_le hy.2.2⟩

theorem w113098.w502595 (h : K.w919035) {c c' : ℕ} {y y' : A.M.F} (hy : K.w113098 c y)
    (hy' : K.w113098 c' y') (hc : c + c' ≤ K.Q ^ 60) : K.w113098 (c + c' + 1) (y ⊞₂ y') := by
  obtain ⟨w971534, hI, hD⟩ := hy
  obtain ⟨w197121, hI', hD'⟩ := hy'
  have hB := w998528 K.level.w872210.box K.level.w366885 w971534 w197121
    (h.w150979 hI ((Nat.le_add_right _ _).trans hc))
    (h.w150979 hI' ((Nat.le_add_left _ _).trans hc))
  have w894435 := h.w152427
  have hR : c * K.ρ + c' * K.ρ ≤ (c + c' + 1) * K.ρ := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨w971534.box w197121, (hI.box hI').mono hR, ?_⟩
  push_cast
  linarith

theorem w113098.v246168 (h : K.w919035) (N : ℕ) {c : ℕ} {y : A.M.F} (hy : K.w113098 c y) :
    K.w113098 (N * c) ((N : ℝ≥0) • y) := by
  refine ⟨hy.1.smul _, by rw [mul_assoc]; exact hy.2.1.smul N, ?_⟩
  rw [w064011, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hy.2.2 (Nat.cast_nonneg N)

theorem w077889.w883480 (h : K.w919035) {y : A.M.F} (hf : A.w152852 y)
    (hy : K.w077889 y) : K.w113098 1 ((K.k : ℝ≥0) • y) := by
  refine ⟨hf.smul _, (hy.1.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
  rw [Nat.cast_one, one_mul, w064011]
  exact (mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg _)).trans h.nodes.2.2

theorem w113098.v791119 (h : K.w919035) {c : ℕ} {y : A.M.F} (hy : K.w113098 c y) (l : ℤ) :
    A.v968609 (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀ :=
  ⟨hy.1.2 l, (w554484 hy.1 hy.2.1 l).trans hy.2.2⟩

theorem w342079 (h : K.w919035) (N : ℕ) {T : A.M.Sub Unit} {x : A.M.F}
    (hT : A.v968609 T) (w795580 : -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀) (hN : N ≤ K.ρ) (hx : K.w113098 1 x) :
    K.w410513 ((N : ℝ≥0) • w560912.v777704 T) ∧ K.w410513 (x ⊞₂ (N : ℝ≥0) • w560912.v777704 T) := by
  obtain ⟨fx, w930499, w252782⟩ := hx
  have w109557 := h.w578368
  have w288486 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.w886673
  have w338389 : A.w152852 ((N : ℝ≥0) • w560912.v777704 T) := (v746865.w152852.v777704 hT).smul _
  have w593586 : w904492.w327685 ((N : ℝ≥0) • w560912.v777704 T : A.M.F) (N * 1) := (w211319 T).smul N
  have w575570 : d.D ((N : ℝ≥0) • w560912.v777704 T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have := h.w108856 9
    have := neg_nonneg.2 (d.nonpos _ hT)
    rw [w064011, d.w086212]
    calc (N : ℝ) * -d.deg T ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
  have w586426 : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (h.w811410 (i := 0) (j := 10) (by norm_num))
  have w744544 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨⟨w338389, w593586.mono (by rw [mul_one]; exact hN.trans w744544),
    w575570.trans (h.w068026 (by norm_num))⟩, ?_⟩
  have w914496 : K.ρ ≤ K.level.w128037 :=
    (Nat.le_mul_of_pos_left _ (h.w037240 60)).trans h.low.1
  have hB := w998528 K.level.w872210.box K.level.w366885 fx w338389
    (w930499.mono (by rw [one_mul]; exact w914496)) (w593586.mono (by rw [mul_one]; exact hN.trans w914496))
  have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ w586426
  refine ⟨fx.box w338389, (w930499.box w593586).mono (by omega), ?_⟩
  have w894435 := h.w152427
  have w047994 : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left w109557.le (one_le_mul_of_one_le_of_one_le (h.w429866 9) w288486)
  have w822706 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
    have e := h.w473987 (i := 9) (j := 10) (by norm_num)
    calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by gcongr
  rw [Nat.cast_one, one_mul] at w252782
  linarith

theorem w434151 (h : K.w919035) : K.w113098 0 0 :=
  ⟨v746865.w152852.v665726, by rw [zero_mul]; exact w904492.w327685.v665726,
    by rw [d.w379477, Nat.cast_zero, zero_mul]⟩

end w444176

end w403962.w816080
