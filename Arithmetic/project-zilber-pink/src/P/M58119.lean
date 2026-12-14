import P.M28615

set_option autoImplicit false
noncomputable section
namespace w399838.w276988.w700015
open w581521 w581521.w063846 Matrix Complex Metric K Function
open w964983 (v376252 v930430)
open H (v481252)
variable {F : ℕ → ℕ} {S : w911996} (w109143 : N.w781405) (cn : w964983.w731612) (w541791 : w964983.w383603) (g : w265480 F)

include w109143 cn w541791 g

theorem v939934 (cN : w240050 F) : w007594 (w733626 F) := fun D R b s l k w456038 f σ a w032096 h m x hx hs t t0 y tr => by
  have n := cN.at g s 0 1 (by omega) a w032096
  have X := a.w115587.2 hx
  have : w219439 (w601798 g s.1) k 0 := ⟨w456038⟩
  have : w219439 (w601798 g s.1) (Finset.univ : Finset (Fin a.m)).card 0 := ⟨(a.ind.fintype_card_le_finrank.trans_eq (by simp)).trans s.2.1.1⟩
  have w118748 : 0 ≤ σ := (mul_nonneg_iff_of_pos_right w338283).1 ((norm_nonneg _).trans (m x X))
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨Θ, d, w236842, e⟩ := w555256 w109143 cn w541791 n (o153732 g s 1) (o153732 g s 4) hx h fun y v =>
    (m y v.1).trans (mul_le_mul_of_nonneg_left (w931963 v.2 (o153732 g s 8)) w118748)
  have w : ((F^[8] R : ℕ) : ℝ) * (F^[4] R : ℕ) ^ k ≤ (F^[9] R : ℕ) := by exact_mod_cast o153732 g s 9
  have e0 := e 0 x (fun _ => le_rfl) ⟨X, by simp [w063846.e2, w063846.w498032.w366591, ad]⟩
  rw [show w555943 (0 : Fin a.m → ℂ) = 1 from funext fun j => by simp [w555943, w810138.ex]] at e0
  have w271445 := (w399938 n hx (z := 0) fun _ => le_rfl).1.trans (w931963 (a := 0) (by simp) (o153732 g s 4))
  obtain ⟨p, p1, -, w042049⟩ := v821721.w013187 (w555943 fun j => I * t j) (Real.exp_pos (-(2 * ‖t‖))) (Real.exp_le_one_iff.2 (by simp)) (fun j => by
      rw [w290548, I_mul_im, ofReal_re, Real.exp_le_exp, Real.exp_le_one_iff]
      constructor <;> nlinarith [t0 j, Real.pi_pos, Real.pi_le_four, (le_abs_self _).trans (norm_le_pi_norm t j)])
    Finset.univ (F^[12] R) Θ (σ * (F^[9] R : ℕ)) (o153732 g s 12) (add_le_add le_rfl (one_div_le_one_div_of_le
      (Nat.cast_pos.2 (o153732 g s 1 : 1 ≤ _)) (Nat.cast_le.2 (o153732 g s 12)))) d
    (fun q v => (w236842 q v).1.trans ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left w w118748))) (by
      calc _ ≤ R * (‖Θ 1‖ * (F^[4] R : ℕ) ^ k) * (F^[9] R : ℕ) := by
            gcongr
            exact hs.trans (by rw [e0]; gcongr)
        _ = (R * F^[4] R ^ k * F^[9] R : ℕ) * ‖Θ 1‖ := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (o153732 g s 12)) (norm_nonneg _))
  have w979360 : F^[12] R ^ 12 ^ (Finset.univ : Finset (Fin a.m)).card ≤ F^[13] R := o153732 g s 13
  generalize F^[12] R ^ 12 ^ (Finset.univ : Finset (Fin a.m)).card = G at p1 w042049 w979360
  have : w219439 (w601798 g s.1) G 13 := ⟨w979360⟩
  choose u v u1 w780697 w991243 using fun j => p1 j (Finset.mem_univ j)
  have w167404 : 6 * G ≤ F^[14] R := o153732 g s 14
  obtain ⟨α, hα, sh⟩ := (cN.at g s 14 15 (by omega) a (w026055 w032096 (o153732 g s 14))).sh (fun j => ((6 * u j : ℕ) : ℚ) / v j) fun j =>
    w663682 (by have := u1 j; omega) (by have := u1 j; have := w780697 j; omega) (by have := w780697 j; omega)
  replace sh := sh _ x y tr
  obtain ⟨z, w337609⟩ : ∃ z : Fin a.m → ℂ, z = fun j => I * t j + ((((6 * u j : ℕ) : ℚ) / v j : ℚ) : ℂ) := ⟨_, rfl⟩
  rw [← w337609] at sh
  have w174531 : ∀ j, 0 ≤ (z j).im := fun j => by rw [w337609, add_im, ratCast_im, add_zero]; exact im j
  have f670928 : w555943 z = p := funext fun j => by
    rw [w991243, w555943, w555943, w810138.ex, w810138.ex, v821721.w882505, ← exp_nat_mul, ← exp_add, w337609]
    congr 1
    push_cast
    ring
  have t1 := (n.ht x hx t t0 y tr).2
  have w253539 := norm_nonneg y
  have w488112 : ‖z‖ ≤ v132842 (F^[1] R + 6) y := le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    have a1 : ((6 * u j : ℕ) : ℝ) / v j ≤ 6 := div_le_of_le_mul₀ (by positivity) (by positivity) (by have := u1 j; norm_cast; omega)
    rw [w337609]
    refine (norm_add_le _ _).trans ?_
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, norm_div, Complex.norm_natCast, Complex.norm_natCast, Nat.cast_add, Nat.cast_ofNat]
    linarith [(norm_le_pi_norm (fun j => I * t j) j).trans (w871580 t)]) (w726036 (by omega))
  have B := w181628 (k := k) ((w399938 n hx w174531).2.trans (mul_le_mul_of_nonneg_right (w567631 w488112 (o153732 g s 6)) (norm_nonneg _))) (norm_nonneg (Θ (w555943 z)))
  rw [← e z _ w174531 sh, f670928] at B
  have c : ((F^[15] R * F^[15] R + G * (2 * F^[1] R) : ℕ) : ℝ) ≤ b := Nat.cast_le.2 ((o153732 g s 17).trans (w298627 g l))
  refine ⟨α, w356506 hα (w298627 g l), le_of_mul_le_mul_right ?_ (Real.exp_pos ((F^[15] R : ℕ) * (F^[15] R : ℕ) * (1 + ‖y‖)))⟩
  calc _ ≤ σ * (F^[9] R : ℕ) * Real.exp (-(2 * ‖t‖)) ^ G := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
        refine mul_le_mul (le_mul_of_one_le_right w118748 (Nat.one_le_cast.2 (o153732 g s 9))) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
        push_cast at c
        nlinarith [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 1 + ‖y‖), mul_le_mul_of_nonneg_left t1 G.cast_nonneg]
    _ ≤ G * (‖f (v481252 D α y)‖ * v132842 (F^[6] R) y ^ k) := w042049.trans (mul_le_mul_of_nonneg_left B G.cast_nonneg)
    _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul ((Nat.cast_le.2 w979360).trans (w542220 (o153732 g s 13))) (w047202 (o153732 g s 8))
          (pow_nonneg w338283.le k) w338283.le).trans ((w018514 (o153732 g s 15)).trans w701821)) (norm_nonneg _)

end w399838.w276988.w700015
