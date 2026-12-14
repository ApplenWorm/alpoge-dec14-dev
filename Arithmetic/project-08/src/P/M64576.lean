import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466

variable {A : v746865} {d : v622112 A} {n : ℕ}

theorem w988138 (U : A.M.Sub Unit) : w904492.w327685 (w560912.v777704 U : A.M.F) 1 := by
  refine ⟨fun a => ?_, w560912.w810909 U (by norm_num), w560912.w768250 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [w560912.w340612, h₀, h₁]

theorem w437912 (N : ℕ) (y : A.M.F) : d.D ((N : ℝ≥0) • y) = N * d.D y := by
  have e := d.w179796 (N : ℝ≥0) 0 y
  rw [w560912.w352774] at e
  rw [e, NNReal.coe_natCast]

theorem w554484 {y : A.M.F} {R : ℕ} (w971534 : A.w152852 y) (hy : w904492.w327685 y R) (l : ℤ) :
    -d.deg (y.step l) ≤ d.D y := by
  have sum := d.w431786 (v746865.v001272.triv A) w971534 hy
  simp only [d.w115126, d.w772610] at sum
  rw [sum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (f := fun i : ℤ => -d.deg (y.step i))
      (fun i _ => neg_nonneg.2 (d.nonpos _ (w971534.2 _))) hl
  · have zero : -d.deg (y.step l) = 0 := by
      rcases le_or_gt l (-(R : ℤ)) with hle | hgt
      · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
        rw [hy.2.1] at mono
        rw [top_le_iff.1 mono, d.w379882, neg_zero]
      · have hR : (R : ℤ) + 1 ≤ l := by
          by_contra hc
          exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
        have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
        rw [hy.2.2] at mono
        rw [le_bot_iff.1 mono, d.w978364, neg_zero]
    rw [zero]
    exact Finset.sum_nonneg fun i _ => neg_nonneg.2 (d.nonpos _ (w971534.2 _))

theorem w977116 {C : ℝ} (hC : d.w292158 C) {y z : A.M.F} {R : ℕ} (hR : 1 ≤ R) (w971534 : A.w152852 y) (w001209 : A.w152852 z)
    (hy : w904492.w327685 y R) (hz : w904492.w327685 z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  have h := d.w659418 (v746865.v001272.triv A) hC one_pos (by exact_mod_cast hR) w971534 w001209 (w438137.2 hy)
    (w438137.2 hz)
  simpa only [d.w115126] using h

namespace v479324.w306008
variable {K : v479324 d n} (h : K.w306008)
include h

theorem w716618 : K.S.c₀ * K.S.w392597 * Real.log (2 * K.S.w392597 / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.S.c₀ := K.S.hA.nonneg
  have w588463 : (1 : ℝ) ≤ K.S.w392597 := by exact_mod_cast K.S.one_le
  have w553964 : Real.log (2 * K.S.w392597 / 1) ≤ 2 * K.S.w392597 := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w367940 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self h.w705503.le (h.v523752 60)
  calc K.S.c₀ * K.S.w392597 * Real.log (2 * K.S.w392597 / 1) ≤ K.S.c₀ * K.S.w392597 * (2 * K.S.w392597) :=
        mul_le_mul_of_nonneg_left w553964 (mul_nonneg c0 (Nat.cast_nonneg _))
    _ = 2 * K.S.c₀ * (K.S.w392597 : ℝ) ^ 2 := by ring
    _ ≤ K.D₀ := h.w894435.trans (w367940.trans h.low.2.2.1)

theorem w150979 {y : A.M.F} {c : ℕ} (hy : w904492.w327685 y (c * K.ρ)) (hc : c ≤ K.Q ^ 60) : w904492.w327685 y K.S.w392597 :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

theorem w086119 {c : ℕ} (hc : c ≤ K.Q ^ 60) : (c : ℝ) * K.D₀ ≤ K.S.w806956 := by
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 60 := by exact_mod_cast hc
  have w288486 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.w886673
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.w578368.le
    _ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.w654653 60).le w288486) h.w578368.le
    _ ≤ K.S.w806956 := h.low.2.1

theorem w614136 : w328699 K := by
  have w109557 := h.w578368
  have w873201 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have w288486 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.w886673
  refine ⟨?low, ?mid, ?w751056, ?mono, ?mv, ?box, ?smul, ?w456294, ?step, ?ind, ?zero⟩
  case low =>
    intro c y hy hc
    obtain ⟨w971534, hI, hD⟩ := hy
    exact ⟨w971534, h.w150979 hI hc, hD.trans (h.w086119 hc)⟩
  case mid =>
    intro c y hy hc
    obtain ⟨w971534, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨w971534, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' w109557.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.w654653 10).le w288486) w109557.le
  case w751056 =>
    intro y hy
    obtain ⟨w971534, hI, hD⟩ := hy
    have q : K.Q ^ 10 ≤ K.Q ^ 60 := Nat.pow_le_pow_right (by have := h.w118401; omega) (by norm_num)
    refine ⟨w971534, h.w150979 hI q, hD.trans ?_⟩
    calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.v321964 (by norm_num)) w873201) w109557.le
      _ ≤ K.S.w806956 := h.low.2.1
  case mono =>
    intro c c' y hy hcc
    obtain ⟨w971534, hI, hD⟩ := hy
    exact ⟨w971534, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) w109557.le)⟩
  case mv =>
    intro g y w971534
    have hD : d.D (g • y) = d.D y := d.w316874 g w971534
    refine ⟨hD, w010284.w225110 g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, w215061⟩ := hy
      exact ⟨w971534.v481252 g, w352097.w028290 hI g, hD ▸ w215061⟩
    · obtain ⟨hI, w215061⟩ := hy
      exact ⟨w352097.w028290 hI g, hD ▸ w215061⟩
    · obtain ⟨-, hI, w215061⟩ := hy
      exact ⟨w971534.v481252 g, w352097.w028290 hI g, hD ▸ w215061⟩
  case box =>
    intro c c' y y' hy hy' hcc
    obtain ⟨w971534, hI, hD⟩ := hy
    obtain ⟨w197121, hI', hD'⟩ := hy'
    have hc : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right _ _) hcc
    have hc' : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left _ _) hcc
    have hB := w977116 K.S.hA.box K.S.one_le w971534 w197121 (h.w150979 hI hc) (h.w150979 hI' hc')
    refine ⟨w971534.box w197121, (hI.box hI').mono (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
    have w894435 := h.w716618
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨w971534, hI, hD⟩ := hy
    refine ⟨w971534.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [w437912, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case w456294 =>
    intro y w971534 hy
    obtain ⟨hI, hD⟩ := hy
    refine ⟨w971534.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, w437912]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2
  case step =>
    intro c y l hy
    obtain ⟨w971534, hI, hD⟩ := hy
    exact ⟨w971534.2 l, (w554484 w971534 hI l).trans hD⟩
  case ind =>
    intro N T x hT w795580 hN hx
    obtain ⟨fx, w930499, w252782⟩ := hx
    have w338389 : A.w152852 ((N : ℝ≥0) • w560912.v777704 T) := (v746865.w152852.v777704 hT).smul _
    have w593586 : w904492.w327685 ((N : ℝ≥0) • w560912.v777704 T : A.M.F) (N * 1) := (w988138 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have w098008 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.w654653 9).le w109557.le
    have w575570 : d.D ((N : ℝ≥0) • w560912.v777704 T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [w437912, d.w086212]
      calc (N : ℝ) * -d.deg T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_left w795580 (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' w098008
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have w776937 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.v321964 (by norm_num)) w873201) w109557.le
    have w586426 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (h.w695891 (i := 0) (j := 10) (by norm_num))
    have w744544 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨⟨w338389, w593586.mono (by rw [mul_one]; exact hN.trans w744544), w575570.trans w776937⟩, ?_⟩
    have hq : (1 : ℕ) ≤ K.Q ^ 60 := h.w078410 60
    have w914496 : K.ρ ≤ K.S.w392597 := le_trans (Nat.le_mul_of_pos_left _ hq) h.low.1
    have hB := w977116 K.S.hA.box K.S.one_le fx w338389 (w930499.mono (by rw [one_mul]; exact w914496))
      (w593586.mono (by rw [mul_one]; exact hN.trans w914496))
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ w586426
    refine ⟨fx.box w338389, (w930499.box w593586).mono (by omega), ?_⟩
    have w894435 := h.w716618
    have w047994 : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left w109557.le (one_le_mul_of_one_le_of_one_le (h.v523752 9) w288486)
    have w822706 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.w189020 (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e w873201) w109557.le
    rw [Nat.cast_one, one_mul] at w252782
    linarith
  case zero =>
    refine ⟨v746865.w152852.v665726, by rw [zero_mul]; exact w904492.w327685.v665726, ?_⟩
    rw [d.w379477, Nat.cast_zero, zero_mul]

end v479324.w306008

theorem w223887 : w357589 := by
  intro A d n K h
  exact h.w614136

theorem w665506 : w931036 := fun _ => w223887

end w439130.E.w816080
