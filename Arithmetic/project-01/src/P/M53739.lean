import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466

namespace w357589

variable {A : v166225} {n : ℕ}

theorem w988138 (U : A.M.Sub Unit) : w904492.w327685 (w560912.v777704 U : A.M.F) 1 := by
  refine ⟨fun a => ?_, w560912.w810909 U (by norm_num),
    w560912.w768250 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [w560912.w340612, h₀, h₁]

theorem w437912 (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.w179796 (N : ℝ≥0) 0 y
  rw [w560912.w352774] at e
  rw [e, NNReal.coe_natCast]

theorem w225110 (g : w354531) (y : A.M.F) : w225675 (A.tow058570.v481252 g y).w219048 = w225675 y.w219048 := by
  have e : (A.tow058570.v481252 g y).w219048 = A.tow058570.v481252 g y.w219048 := by
    rw [w560912.w219048, A.tow058570.w882102]; rfl
  rw [e, w903466.w225675, w903466.w225675, ← (A.tow058570.w342734 g).dist_eq y.w219048 0,
    A.tow058570.w396783]

end w357589

namespace v479324.w306008
variable {A : v166225} {n : ℕ} {K : v479324 A n} (h : K.w306008)
include h

private theorem w460367 : K.S.w894435 ≤ K.D₀ :=
  h.w894435.trans ((div_le_self h.w705503.le (h.v523752 60)).trans h.low.2.2.1)

private theorem w177340 {c : ℕ} {y : A.M.F} (hy : K.w143539 c y) (hc : c ≤ K.Q ^ 200) :
    K.S.w135607 y := by
  obtain ⟨w971534, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have w288486 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.w886673
  refine ⟨w971534, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.w578368.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.w654653 200).le w288486) h.w578368.le
    _ ≤ K.S.w806956 := h.low.2.1

private theorem w089178 {y : A.M.F} (hy : K.w698470 y) : K.S.w135607 y := by
  obtain ⟨w971534, hI, hD⟩ := hy
  have w873201 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.w118401; omega) (by norm_num)
  refine ⟨w971534, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.v321964 (by norm_num)) w873201)
          h.w578368.le
    _ ≤ K.S.w806956 := h.low.2.1

private theorem w614136 (transfer : v518328) : w328699 K := by
  have w109557 := h.w578368
  have w873201 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have w288486 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.w886673
  have w894435 := h.w460367
  refine ⟨fun c y hy hc => h.w177340 hy hc, ?mid, fun y hy => h.w089178 hy, ?mono, ?mv, ?box,
    ?smul, ?w456294, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨w971534, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨w971534, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' w109557.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.w654653 10).le w288486) w109557.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨w971534, hI, hD⟩ := hy
    exact ⟨w971534, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) w109557.le)⟩
  case mv =>
    intro g y w971534
    have hD : A.D (g • y) = A.D y := A.w316874 g w971534
    refine ⟨hD, w357589.w225110 g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, w215061⟩ := hy
      exact ⟨w971534.v481252 g, w352097.w028290 hI g, hD ▸ w215061⟩
    · obtain ⟨-, hI, w215061⟩ := hy
      exact ⟨w971534.v481252 g, w352097.w028290 hI g, hD ▸ w215061⟩
    · obtain ⟨-, hI, w215061⟩ := hy
      exact ⟨w971534.v481252 g, w352097.w028290 hI g, hD ▸ w215061⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.w118401; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.w177340 hy hc) (h.w177340 hy' hc')).1
    obtain ⟨w971534, hI, hD⟩ := hy
    obtain ⟨w197121, hI', hD'⟩ := hy'
    refine ⟨w971534.box w197121, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨w971534, hI, hD⟩ := hy
    refine ⟨w971534.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [w357589.w437912, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case w456294 =>
    intro y hy
    obtain ⟨w971534, hI, hD⟩ := hy
    refine ⟨w971534.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, w357589.w437912]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨w971534, hI, hD⟩ := hy
    exact ⟨w971534.2 l, (K.S.w727006.box.step y _ l w971534 hI).trans hD⟩
  case ind =>
    intro N T x hT w795580 hN hx
    have w328808 := h.w177340 hx (h.w078410 200)
    obtain ⟨fx, w930499, w252782⟩ := hx
    have w338389 : A.w152852 ((N : ℝ≥0) • w560912.v777704 T) := (v166225.w152852.v777704 hT).smul _
    have w593586 : w904492.w327685 ((N : ℝ≥0) • w560912.v777704 T : A.M.F) (N * 1) :=
      (w357589.w988138 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have w098008 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.w654653 9).le w109557.le
    have w575570 : A.D ((N : ℝ≥0) • w560912.v777704 T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [w357589.w437912, A.w086212]
      calc (N : ℝ) * -A.v957260 T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left w795580 (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' w098008
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have w776937 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.v321964 (by norm_num)) w873201) w109557.le
    have w586426 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.w695891 (i := 0) (j := 10) (by norm_num))
    have w744544 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have w344452 : K.w698470 ((N : ℝ≥0) • w560912.v777704 T) :=
      ⟨w338389, w593586.mono (by rw [mul_one]; exact hN.trans w744544), w575570.trans w776937⟩
    refine ⟨w344452, ?_⟩
    have hB := (transfer K.S x _ w328808 (h.w089178 w344452)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ w586426
    refine ⟨fx.box w338389, (w930499.box w593586).mono (by omega), ?_⟩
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
    refine ⟨v166225.w152852.v665726, by rw [zero_mul]; exact w904492.w327685.v665726, ?_⟩
    rw [A.w379477, Nat.cast_zero, zero_mul]

end v479324.w306008

theorem w665506 : w931036 := fun transfer _ _ _ h => h.w614136 transfer

end w439130.w906888.w682013.v992012
