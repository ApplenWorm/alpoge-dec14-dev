import P.M28615

set_option autoImplicit false
noncomputable section
namespace w399838.w276988.w700015
open w581521 w581521.w063846 Matrix Complex Metric K Function
open w964983 (v376252 v930430)
open H (v481252)
variable {F : ℕ → ℕ} {S : w911996} (w109143 : N.w781405) (cn : w964983.w731612) (w541791 : w964983.w383603) (g : w265480 F)

include w109143 cn w541791 g

theorem w609506 (w144888 : w190024 F) (cN : w240050 F) (co : w731612 F) : w153551 (w733626 F) := fun D R b s l k f σ h m y hy => by
  obtain ⟨γ, i, a, w032096, q⟩ := w144888.at g s 0 1 (by omega) y hy
  have n := cN.at g s 1 2 (by omega) a w032096
  have u := v783488.w851393.w206181 i
  have w223984 := (n.sys y hy γ u q).trans (w726036 (o153732 g s 2))
  obtain ⟨t, t0, x, hx, tr⟩ := q
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨Θ, -, w236842, e⟩ := w555256 w109143 cn w541791 n (o153732 g s 2) (o153732 g s 6) hx h fun y u => m y (w580305 (w298627 g l) u)
  have w630743 := (w399938 n hx im).1.trans (w567631 ((w871580 t).trans (((n.ht x hx t t0 _ tr).2.trans (w726036 (o153732 g s 2))).trans
    (w567631 w223984 (o153732 g s 6)))) (o153732 g s 10))
  replace w236842 := (w236842 _ (w695880 im)).1
  replace e := e _ _ im tr
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have w367541 : v376252 D y ≤ ‖D.w825404 (v930430 D γ) y‖ := (abs_le_of_sq_le_sq' (by
    nlinarith [sq_nonneg ‖D.w825404 (v930430 D γ) y‖, (c0 y hy).1, (c0 y hy).2.1, (c0 _ tr.1).2.1, (w964983.P.w733844 cn u hy).2.2]) (norm_nonneg _)).2
  have c1 : (1 : ℝ) ≤ (F^[6] R : ℕ) := Nat.one_le_cast.2 (o153732 g s 6)
  have w118748 : 0 ≤ σ := (mul_nonneg_iff_of_pos_right (by positivity)).1 ((norm_nonneg _).trans w236842)
  have p := @w338283 (F^[2] R) _ _ y
  have p' := @w338283 (F^[10] R) _ _ y
  rw [h.2 γ i y hy, norm_mul, norm_pow, mul_comm] at e
  calc _ ≤ _ := w181628 (k := k) (((co.at g s 0 2).1 y hy).2.1.trans (mul_le_mul_of_nonneg_left w367541 p.le)) (norm_nonneg (f y))
    _ ≤ σ * (F^[6] R : ℕ) ^ k * v132842 (F^[10] R) y ^ k * v132842 (F^[2] R) y ^ k := by rw [v930430, e]; gcongr
    _ = σ * ((F^[6] R : ℕ) * v132842 (F^[10] R) y * v132842 (F^[2] R) y) ^ k := by ring
    _ ≤ σ * v132842 b y ^ k := by
      gcongr
      exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (w542220 (o153732 g s 6)) p'.le).trans (w018514 (o153732 g s 11))) p.le).trans
        (w018514 ((o153732 g s 12).trans (w298627 g l)))
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w159653 k.le_succ) w118748

end w399838.w276988.w700015
