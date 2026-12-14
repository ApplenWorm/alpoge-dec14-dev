module

public import P.M13618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w618544

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v173046.w811983

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

set_option maxHeartbeats 800000 in
theorem w792913 {sc : w816080} (w890153 : w648824.w841544 sc) {x x' : w.A.M.F}
    (hx : w.v090508 x (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T))
    (hx' : w.v090508 x' (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T)) :
    sc.ω.w953472 (w648824.v670591 sc 5 / 4) fun P => dist x x' ≤ dist (w.A.w420401 P x) (w.A.w420401 P x') + 2 * w648824.v670591 sc 3 := by
  classical
  set T := sc.T with w954161
  set G := sc.G with w281082
  set u : ℝ := T ^ (1 / 100 : ℝ) with hu
  set R : ℝ := 2 * u * G with hR
  set B : ℝ := R ^ 9 / 10 ^ 9 with hB
  set w694113 := w648824.v670591 sc 3 with w795265
  set w574061 := w648824.v670591 sc 5 with w983877
  have w879478 : (100 : ℝ) ≤ T := sc.w487912
  have w743664 : T ≤ G := sc.w935568
  have w404670 : 0 < T := by linarith
  have w172530 : T ≠ 0 := w404670.ne'
  have w857782 : 1 ≤ T := by linarith
  have w736210 : 0 < G := by linarith
  have w417284 : 1 ≤ G := by linarith
  have hu1 : 1 ≤ u := Real.one_le_rpow w857782 (by norm_num)
  have w070823 : u ≤ T := by
    calc u ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = T := Real.rpow_one T
  have w221876 : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) w736210.le
  have w551013 : R ≤ 2 * G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (w070823.trans w743664) w736210.le
    rw [hR]; nlinarith
  set S : ℝ := R + 1 with hS
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have w901280 : S ≠ 0 := hS0.ne'
  have w886785 : S ≤ 3 * G ^ 2 := by nlinarith
  set δ : ℝ := 1 / T ^ 2 with hδ
  have w522544 : 0 < δ := div_pos one_pos (pow_pos w404670 2)
  have w903400 : δ ≤ 1 / T := by
    rw [hδ, div_le_div_iff₀ (pow_pos w404670 2) w404670]; nlinarith
  have hRS : R + 2 * δ ≤ S := by
    have : 1 / T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ w404670 (by norm_num)]; linarith
    linarith
  set L := Real.log T with hL
  have w621942 : T = Real.exp L := (Real.exp_log w404670).symm
  have w327293 : 5000 ≤ L := by
    have w798747 : (10 : ℝ) ^ 5000 ≤ T := w890153.1
    have w754179 : (1 : ℝ) ≤ Real.log 10 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 10 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h := Real.log_le_log (by positivity) w798747
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have w166399 : w694113 = Real.exp (L * (-(1 / 27))) := by
    rw [w795265]
    show sc.T ^ (-((1 / 3 : ℝ) ^ 3)) = _
    rw [Real.rpow_def_of_pos w404670]
    norm_num
    all_goals exact hL.symm
  have w337467 : w574061 = Real.exp (L * (-(1 / 243))) := by
    rw [w983877]
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    rw [Real.rpow_def_of_pos w404670]
    norm_num
    all_goals exact hL.symm
  have w115344 : 0 < w694113 := by rw [w166399]; exact Real.exp_pos _
  have w133930 : 1 / T = Real.exp (-L) := by
    rw [Real.exp_neg, ← w621942, one_div]
  have w842324 : 1 / T ≤ w694113 := by
    rw [w133930, w166399]; exact Real.exp_le_exp.2 (by linarith)
  have w114572 : 0 < 1 / T := div_pos one_pos w404670
  have w544113 : 1 / T ≤ w574061 := by
    rw [w133930, w337467]; exact Real.exp_le_exp.2 (by linarith)
  have w306891 : 16 / T ≤ w694113 := by
    have hsplit : Real.exp (L * (-(1 / 27))) = Real.exp (-L) * Real.exp (L * (26 / 27)) := by
      rw [← Real.exp_add]; congr 1; ring
    have w619423 : (16 : ℝ) ≤ Real.exp (L * (26 / 27)) := by
      linarith [Real.add_one_le_exp (L * (26 / 27))]
    have h' : 16 / T = Real.exp (-L) * 16 := by rw [div_eq_mul_one_div, w133930]; ring
    rw [h', w166399, hsplit]
    exact mul_le_mul_of_nonneg_left w619423 (Real.exp_pos _).le
  set K : ℝ := w694113 ^ 2 / (32 * S) with hK
  have hK0 : 0 < K := div_pos (pow_pos w115344 2) (by linarith)
  have w415612 : G * T ≤ G / sc.e := by
    rw [le_div_iff₀ sc.w126749]
    have h1 : sc.e * T ≤ 1 := by
      have := sc.w174030
      rw [le_div_iff₀ w404670] at this
      linarith
    nlinarith
  have w609081 : (G * T) ^ 20 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ (by positivity) w415612 20).trans sc.w659948
  have w437587 : 0 < sc.ω.Λ := lt_of_lt_of_le (by positivity) w609081
  have w531659 : (B + B + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) ≤ w574061 / 4 := by
    rw [div_le_iff₀ (mul_pos hK0 w437587)]
    have hB' : B ≤ 512 * G ^ 18 := by
      have h1 : B ≤ R ^ 9 := div_le_self (pow_nonneg w221876 9) (by norm_num)
      have h2 : R ^ 9 ≤ (2 * G ^ 2) ^ 9 := pow_le_pow_left₀ w221876 w551013 9
      calc B ≤ _ := h1.trans h2
        _ = 512 * G ^ 18 := by ring
    have w749463 : 2 * S / δ = 2 * S * T ^ 2 := by rw [hδ]; field_simp
    have w944431 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ w404670.le w743664 2
    have hS2 : S ^ 2 ≤ 9 * G ^ 4 :=
      (pow_le_pow_left₀ hS0.le w886785 2).trans (le_of_eq (by ring))
    have w816346 : G ^ 6 ≤ G ^ 18 := pow_le_pow_right₀ w417284 (by norm_num)
    have hmid : 2000 * S * (2 * S / δ) ≤ 36000 * G ^ 18 := by
      rw [w749463]
      calc 2000 * S * (2 * S * T ^ 2) = 4000 * S ^ 2 * T ^ 2 := by ring
        _ ≤ 4000 * (9 * G ^ 4) * G ^ 2 := by gcongr
        _ = 36000 * G ^ 6 := by ring
        _ ≤ 36000 * G ^ 18 := by gcongr
    have w800715 : 10 ^ 5 * G ^ 18 ≤ w574061 / 4 * (K * sc.ω.Λ) := by
      have heq : w574061 / 4 * (K * sc.ω.Λ) = w574061 * w694113 ^ 2 * sc.ω.Λ / (128 * S) := by
        rw [hK]; field_simp; ring
      rw [heq, le_div_iff₀ (by linarith)]
      have w221341 : (384 * 10 ^ 5 : ℝ) ≤ T ^ 17 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w879478 17)
      have w784110 : 0 ≤ G ^ 20 := by positivity
      calc 10 ^ 5 * G ^ 18 * (128 * S) ≤ 10 ^ 5 * G ^ 18 * (128 * (3 * G ^ 2)) := by gcongr
        _ = (384 * 10 ^ 5) * G ^ 20 := by ring
        _ ≤ T ^ 17 * G ^ 20 := mul_le_mul_of_nonneg_right w221341 w784110
        _ = (1 / T) * (1 / T) ^ 2 * (G * T) ^ 20 := by field_simp
        _ ≤ w574061 * w694113 ^ 2 * sc.ω.Λ := by
          have h1 : (1 / T) * (1 / T) ^ 2 ≤ w574061 * w694113 ^ 2 :=
            mul_le_mul w544113 (pow_le_pow_left₀ w114572.le w842324 2) (by positivity)
              (w114572.le.trans w544113)
          exact mul_le_mul h1 w609081 (by positivity) (mul_nonneg (w114572.le.trans w544113) (sq_nonneg _))
    have w280478 : 0 ≤ G ^ 18 := by positivity
    linarith
  obtain ⟨y, z, hy, hz, -, -, -, w892596⟩ := w.w063073 hx hx' w522544 hRS hRS
  refine (w892596 sc.ω K hK0).mono sc.ω w531659 fun P _ hP => ?_
  obtain ⟨-, hP2⟩ := hP
  have w398071 : 8 * S * K = (w694113 / 2) ^ 2 := by rw [hK]; field_simp; ring
  rw [w398071] at hP2
  have w579870 : 0 ≤ dist y z := dist_nonneg
  have ha0 : 0 ≤ dist (w.A.w420401 P y) (w.A.w420401 P z) := dist_nonneg
  have hc0 : 0 ≤ w694113 / 2 := by linarith
  have hsq : dist y z ^ 2 ≤ (dist (w.A.w420401 P y) (w.A.w420401 P z) + w694113 / 2) ^ 2 := by
    nlinarith [mul_nonneg ha0 hc0]
  have hyz : dist y z ≤ dist (w.A.w420401 P y) (w.A.w420401 P z) + w694113 / 2 := by
    by_contra hcon
    push_neg at hcon
    have h := mul_self_lt_mul_self (add_nonneg ha0 hc0) hcon
    rw [← sq, ← sq] at h
    linarith
  have hr1 := w.w429674 P y x
  have w367731 := w.w429674 P z x'
  have h4 := dist_triangle4 x y z x'
  have w554280 := dist_triangle4 (w.A.w420401 P y) (w.A.w420401 P x) (w.A.w420401 P x') (w.A.w420401 P z)
  have c1 : dist x y = dist y x := dist_comm _ _
  have c2 : dist (w.A.w420401 P x') (w.A.w420401 P z) = dist (w.A.w420401 P z) (w.A.w420401 P x') := dist_comm _ _
  have w399631 : 2 / T = 2 * (1 / T) := by ring
  have w915526 : 16 / T = 16 * (1 / T) := by ring
  linarith

end w920300.v173046.w618544
