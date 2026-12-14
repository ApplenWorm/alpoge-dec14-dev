import P.M28615

set_option autoImplicit false
noncomputable section
namespace w399838.w276988.w700015
open w581521 w581521.w063846 Matrix Complex Metric K Function
open w964983 (v376252 v930430)
open H (v481252)
variable {F : ℕ → ℕ} {S : w911996} (w109143 : N.w781405) (cn : w964983.w731612) (w541791 : w964983.w383603) (g : w265480 F)

theorem w695888 {D : w063846} {C : D.v410370} {i} (h : {i} ∈ C.𝒯 3) (y) : ‖C.θ 3 y i‖ ≤ w644468 C y * ‖C.θ 3 y‖ := by
  have := Finset.single_le_sum (f := fun T => ∏ i ∈ T, ‖C.θ 3 y i‖ / ‖C.θ 3 y‖) (fun T _ => by positivity) h
  rw [Finset.prod_singleton] at this
  rcases (norm_nonneg (C.θ 3 y)).eq_or_lt with e | e
  · exact (norm_le_pi_norm _ i).trans_eq (by rw [← e, mul_zero])
  · exact (div_le_iff₀ e).1 this
include w109143 cn w541791 g

theorem up (w910061 : w964983.w671498) (p1 : Z.w066017) (nm : w451509 F S) (w144888 : w190024 F) (cN : w240050 F) (nu : w245590 F S) : w335341 (w733626 F) S := fun D R b s l y hy => by
  obtain ⟨γ, i, a, w032096, q⟩ := w144888.at g s 0 1 (by omega) y hy
  have n := cN.at g s 1 2 (by omega) a w032096
  obtain ⟨r1, ⟨k, w456038, -, w450000, w357546, -⟩, one, -⟩ := nm.nm D 3 R s ⟨three_pos, dvd_rfl, o153732 g s 0⟩
  have u : w923070 (F^[2] R) (S.C D) := nu.at g s 0 2
  generalize S.C D = C at *
  have hb := (C.base 3 three_pos dvd_rfl).1
  have : w219439 (w601798 g s.1) k 1 := ⟨w456038⟩
  have : w219439 (w601798 g s.1) (C.r 3) 1 := ⟨r1⟩
  refine ⟨γ, i, a, w026055 w032096 (w298627 g l), q, (Z.w384949.w004847 hb hy i).ge.trans ?_⟩
  generalize v089970 γ y = y at q ⊢
  obtain ⟨t, t0, x, hx, tr⟩ := q
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨E, hE⟩ := p1 D _ _ _ k hb w357546 1
  have w223984 := (n.ht x hx t t0 _ tr).1
  have p := @w338283 (F^[2] R) _ _ y
  have key : ∀ T ∈ C.𝒯 3, ∏ i ∈ T, ‖C.θ 3 y i‖ / ‖C.θ 3 y‖ ≤ (F^[12] R : ℕ) * Real.exp (-‖t‖) * v132842 (F^[7] R) t := fun T hT => by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (one T hT)
    obtain ⟨Θ, d, w236842, e⟩ := w555256 w109143 cn w541791 n (o153732 g s 2) (o153732 g s 6) hx (w357546 i) fun y v =>
      (norm_le_pi_norm _ i).trans ((u y v.1).1.trans (w931963 v.2 (o153732 g s 9)))
    have w : ((F^[9] R : ℕ) : ℝ) * (F^[6] R : ℕ) ^ k ≤ (F^[12] R : ℕ) := by exact_mod_cast o153732 g s 12
    have z := w910061 D k _ w450000 (show w964983.w488775 D k (C.θ 3 · i) from ⟨E ^ 2, fun y v => by
      obtain ⟨γ, -, a⟩ := hE y v
      have a1 := pow_le_pow_left₀ (norm_nonneg _) (w695888 hT y) 2
      have a0 : 0 ≤ v376252 D y := norm_nonneg _
      have a2 := pow_nonneg a0 k
      have a3 : 0 ≤ w644468 C y := Finset.sum_nonneg fun _ _ => by positivity
      have w560602 : 0 ≤ ‖C.θ 3 y‖ ^ 2 * v376252 D y ^ k := by positivity
      refine (mul_le_mul_of_nonneg_right a1 a2).trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) a 2))
      rw [mul_pow, mul_assoc, mul_pow, pow_one]
      have w531508 := le_mul_of_one_le_left (add_nonneg zero_le_one w560602) (le_add_of_nonneg_right (norm_nonneg (v089970 γ y)) : (1 : ℝ) ≤ _)
      exact mul_le_mul_of_nonneg_left (((le_add_of_nonneg_left zero_le_one).trans w531508).trans
        (le_self_pow₀ ((le_add_of_nonneg_right w560602).trans w531508) two_ne_zero)) (sq_nonneg _)⟩)
    have m := w695880 (b := F^[2] R) im
    have r : (1 : ℝ) < 1 + 1 / (F^[2] R : ℕ) := lt_add_of_pos_right _ (one_div_pos.2 (Nat.cast_pos.2 (o153732 g s 2 : 1 ≤ _)))
    have A := w094688 t0 ((w236842 _ m).1.trans w) fun j => by
      have v : ‖w555943 (fun j => I * t j) j‖ ≤ Real.exp (-t j) := (w290548 _ j).trans_le (Real.exp_le_exp.2 (by
        rw [I_mul_im, ofReal_re]; nlinarith [t0 j, Real.pi_gt_three]))
      have z0 := (w236842 _ (v821721.w215508 m j (mem_closedBall_self (zero_le_one.trans r.le)))).2 z ⟨j, update_self ..⟩
      have := dist_le_div_mul_dist_of_mapsTo_ball ((v821721.w367446 d m j).mono ball_subset_closedBall) (R₂ := (F^[12] R : ℕ)) (fun w' v' => by
        beta_reduce; rw [z0, mem_closedBall_zero_iff]; exact (w236842 _ (v821721.w215508 m j (ball_subset_closedBall v'))).1.trans w)
        (mem_ball_zero_iff.2 ((v.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (t0 j)))).trans_lt r))
      beta_reduce at this
      rw [z0, update_eq_self, dist_zero_right, dist_zero_right] at this
      exact this.trans (mul_le_mul (div_le_self (Nat.cast_nonneg _) r.le) v (norm_nonneg _) (Nat.cast_nonneg _))
    have B := (pow_le_pow_left₀ (norm_nonneg _) ((w399938 n hx im).1.trans (w925313 (w871580 t))) k).trans (w047202 (o153732 g s 4))
    rw [Finset.prod_singleton, div_eq_mul_inv, e _ _ im tr, mul_assoc]
    exact mul_le_mul A ((mul_le_mul B (((one_div _).ge.trans (div_le_of_le_mul₀ (norm_nonneg _) p.le (u y tr.1).2)).trans
      (w567631 (w223984.trans (w726036 (o153732 g s 2))) (o153732 g s 6))) (by positivity) w338283.le).trans (w018514 (o153732 g s 7))) (by positivity) (by positivity)
  have c : (C.𝒯 3).card ≤ 2 ^ C.r 3 := (Finset.card_le_univ _).trans_eq (by simp)
  have w747348 : ((2 * F^[2] R : ℕ) : ℝ) ≤ b := Nat.cast_le.2 ((o153732 g s 3).trans (w298627 g l))
  have w277002 : (0 : ℝ) < b := Nat.cast_pos.2 ((o153732 g s 0 : 1 ≤ _).trans (w298627 g l))
  have v : ‖y‖ / b ≤ (1 + ‖t‖) / 2 := by
    rw [div_le_iff₀ w277002]
    push_cast at w747348
    nlinarith [norm_nonneg t]
  calc _ ≤ _ := Finset.sum_le_card_nsmul _ _ _ key
    _ ≤ (2 ^ C.r 3 : ℕ) * ((F^[12] R : ℕ) * Real.exp (-‖t‖) * (((2 * F^[7] R * F^[7] R) ^ F^[7] R : ℕ) * Real.exp ((1 + ‖t‖) / 2))) := by
      have := @w338283 (F^[7] R) _ _ t
      rw [nsmul_eq_mul]
      exact mul_le_mul (Nat.cast_le.2 c) (mul_le_mul_of_nonneg_left (w085991 (o153732 g s 7)) (by positivity)) (by positivity) (by positivity)
    _ = (2 ^ C.r 3 * F^[12] R * (2 * F^[7] R * F^[7] R) ^ F^[7] R : ℕ) * Real.exp 1 * Real.exp (-((1 + ‖t‖) / 2)) := by
      rw [mul_assoc _ (Real.exp 1), ← Real.exp_add, show 1 + -((1 + ‖t‖) / 2) = -‖t‖ + (1 + ‖t‖) / 2 by ring, Real.exp_add,
        Nat.cast_mul, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (Nat.cast_nonneg _)).trans
      (by norm_cast; exact (o153732 g s 15).trans (w298627 g l))) (Real.exp_le_exp.2 (neg_le_neg v)) (by positivity) w277002.le

end w399838.w276988.w700015
