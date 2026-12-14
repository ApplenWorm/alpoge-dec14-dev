import P.M64480
import P.M29672
import P.M07912

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w299695.w061498
open w810138 Finset Matrix Complex Metric w920401.A
open w810138.w468798 (w541248 w612121 sym w074208)
open w810138.N (w794850)
open scoped ContDiff
variable {g : ℕ}

theorem w031431 (g : ℕ) : 4 * ((g + 1 : ℝ) ^ (g + 1) * 4 ^ g) ^ 2 ≤ o153732 g ∧ (7 * g + 1 : ℝ) ^ g ≤ o153732 g ∧
    4 * ((g + 1 : ℝ) * 4 ^ g) ≤ o153732 g ∧ (16 : ℝ) ≤ o153732 g := by
  have h1 : 4 * ((g + 1) * 4 ^ g) ≤ o153732 g := le_trans (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_right _
    (Nat.le_self_pow (Nat.succ_ne_zero g) _)).trans (Nat.le_self_pow two_ne_zero _))) (w992543 g).1
  have h2 : 2 ^ 4 ≤ o153732 g := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h3 : _ ≤ o153732 g := (w992543 g).1
  have h4 : _ ≤ o153732 g := (w992543 g).2
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem w576719 (v : w541248 g) {i j : Fin g} (h : i ≤ j) : sym v i j = v ⟨(i, j), h⟩ := dif_pos h

theorem w437025 (v : w541248 g) (i j : Fin g) : sym v i j = sym v j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [w576719 v h.le]; symm; exact dif_neg h.not_ge
  · rfl
  · rw [w576719 v h.le]; exact dif_neg h.not_ge

theorem w148531 (i j : Fin g) : ∃ p, ∀ v : w541248 g, sym v i j = v p :=
  (le_total i j).elim (fun h => ⟨_, fun v => w576719 v h⟩) fun h => ⟨_, fun v => (w437025 v i j).trans (w576719 v h)⟩

theorem w107502 (t : w632472 g → ℝ) (p : w612121 g) : (v458770 t p).re = w351761 p t := by simp [v458770]
theorem w096733 (t : w632472 g → ℝ) (p : w612121 g) : (v458770 t p).im = w281531 p.1.1 p.1.2 t := by simp [v458770]

theorem w782370 {t : w632472 g → ℝ} {u : w541248 g} (h1 : ∀ p, w351761 p t = (u p).re) (h2 : ∀ i j, i ≤ j → w281531 i j t = w580876 u i j) : v458770 t = u :=
  funext fun p => Complex.ext ((w107502 t p).trans (h1 p)) ((w096733 t p).trans ((h2 _ _ p.2).trans (congrArg im (w576719 u p.2))))

theorem w283988 {t : w632472 g → ℝ} {v : w541248 g} {ρ : ℝ} (h : v ∈ closedBall (v458770 t) ρ) (i j : Fin g) : |w580876 v i j - w281531 i j t| ≤ ρ := by
  wlog l : i ≤ j generalizing i j
  · have := this j i (le_of_not_ge l)
    rwa [w580876, w437025, w281531, w909983] at this
  rw [w580876, w576719 v l, ← w096733 t ⟨(i, j), l⟩, ← sub_im]
  exact (abs_im_le_norm _).trans ((norm_le_pi_norm (v - v458770 t) _).trans (mem_closedBall_iff_norm.1 h))

theorem w058890 {t : w632472 g → ℝ} {v : w541248 g} (h : v ∈ closedBall (v458770 t) (1 / (o153732 g : ℝ) ^ 3)) :
    v ∈ w583508 g ∧ ∀ i, w396367 i t ≤ 2 * w580876 v i i := by
  obtain ⟨a, b, c, d⟩ := w305471 (Y := w580876 v) (w317477 t) (one_le_pow₀ (by norm_num)) (w972652 t) (w031431 g).1 (w283988 h)
  refine ⟨⟨b, c, d, fun p => ?_⟩, a⟩
  have h1 := (abs_re_le_norm _).trans ((norm_le_pi_norm (v - v458770 t) p).trans (mem_closedBall_iff_norm.1 h))
  have h2 : 1 / (o153732 g : ℝ) ^ 3 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith [(w031431 g).2.2.2])) (by positivity)
  rw [Pi.sub_apply, sub_re, w107502] at h1
  linarith [abs_sub_abs_le_abs_sub (v p).re (w351761 p t), show |w351761 p t| < 1 from w663522 _]

theorem w066814 {v Δ : w541248 g} {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p : w612121 g, ‖Δ p‖ ≤ a * min (w580876 v p.1.1 p.1.1) (w580876 v p.1.2 p.1.2) ^ 2) :
    w851052 v Δ ≤ (o153732 g : ℝ) ^ 2 / 2 * a := by
  refine (sum_le_card_nsmul _ _ a fun p _ => div_le_of_le_mul₀ (sq_nonneg _) a0 (h p)).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (w318033 g)).trans ?_) a0
  have h1 := (w031431 g).2.2.1
  have h2 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h3 : (0 : ℝ) ≤ g := g.cast_nonneg
  have h4 : 4 * (g : ℝ) ≤ o153732 g := by nlinarith
  push_cast
  nlinarith

theorem w854405 {v Δ : w541248 g} (w573381 : v ∈ w583508 g) {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p, ‖Δ p‖ ≤ a) : 1 / (o153732 g : ℝ) ^ 4 * w851052 v Δ ≤ 1 / 2 * a := by
  have w314287 : (0 : ℝ) < o153732 g := by linarith [(w031431 g).2.2.2]
  refine (mul_le_mul_of_nonneg_left (w066814 (a := a * (o153732 g : ℝ) ^ 2) (by positivity) fun p => (h p).trans ?_)
    (by positivity)).trans_eq (by field_simp)
  rw [mul_assoc, ← mul_pow, mul_min_of_nonneg _ _ w314287.le]
  exact le_mul_of_one_le_right a0 (one_le_pow₀ (le_min (w573381.1 _).le (w573381.1 _).le))

theorem w613966 (p : w612121 g) : ContDiff ℝ ω fun t => v458770 t p :=
  w988772 (by simp only [w107502]; exact w701703 (w311921 g).2 (w885231 (w775191 (.inl p))))
    (by simp only [w096733]; exact w701703 (w311921 g).2 (v121055 (List.subset_append_right _ (w556393 g)) (w566760 p.1.1 p.1.2)))

theorem v807956 {ψ : w541248 g → w541248 g} {δ : w612121 g → w541248 g → w541248 g} (hs : ∀ p, w193074 (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ w583508 g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (w632472 g → ℝ) → w541248 g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ w583508 g ∧ T t + ψ (T t) = v458770 t) ∧
      (∀ p, w794850 p → ∃ t, sym (T t) = p) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => v458770 t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (w351761 p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (v885041 i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (w221971 (k + 1)) t ξ| ≤ Λ) → w851052 (T t) (fderiv ℝ T t ξ) ≤ (o153732 g : ℝ) ^ 7 * Λ := by
  obtain ⟨-, w570428, w074350, w809400⟩ := w031431 g
  have w314287 : (0 : ℝ) < o153732 g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have w586492 : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ o153732 g := by nlinarith
  have w684781 : 3 * (g : ℝ) + 1 ≤ o153732 g := by nlinarith
  have e0 : 0 < 1 / (o153732 g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (o153732 g : ℝ) ^ 3 = o153732 g * (1 / (o153732 g : ℝ) ^ 4) := by field_simp
  have e2 : (o153732 g : ℝ) ^ 2 * ((o153732 g : ℝ) ^ 2 * (1 / (o153732 g : ℝ) ^ 4)) = 1 := by field_simp
  have w464246 : ∀ v ∈ w583508 g, AnalyticAt ℂ ψ v := fun v w573381 => AnalyticAt.pi fun p => (hs p v w573381).1
  have dp : ∀ v ∈ w583508 g, ∀ Δ p, ‖fderiv ℂ ψ v Δ p‖ ≤ 1 / (o153732 g : ℝ) ^ 4 * w851052 v Δ := fun v w573381 Δ p => by
    rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v w573381).1.differentiableAt]
    exact (hs p v w573381).2.2 Δ
  have hf : ∀ v ∈ w583508 g, ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ := fun v w573381 Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2
    fun p => (dp v w573381 Δ p).trans (w854405 w573381 (norm_nonneg _) (norm_le_pi_norm Δ))
  have w942729 : ∀ v ∈ w583508 g, ‖ψ v‖ ≤ 1 / (o153732 g : ℝ) ^ 4 := fun v w573381 => (pi_norm_le_iff_of_nonneg e0.le).2 fun p => (hs p v w573381).2.1
  obtain ⟨τ, hτ⟩ := v308409 (R := w583508 g) (ψ := ψ) (ρ := 1 / (o153732 g : ℝ) ^ 3) (by positivity) fun v w573381 =>
    ⟨w464246 v w573381, (w942729 v w573381).trans (by rw [e1]; nlinarith), hf v w573381⟩
  replace hτ := fun t => hτ (v458770 t) fun v w573381 => (w058890 w573381).1
  have w537118 : ContDiff ℝ ω (v458770 (g := g)) := contDiff_pi.2 w613966
  have w255866 := w701264 (fun t => (hτ t).1) w537118
  have w975152 := fun t => w058890 (hτ t).2.1
  have key : ∀ t ξ, fderiv ℝ (fun t => τ (v458770 t)) t ξ + fderiv ℂ ψ (τ (v458770 t)) (fderiv ℝ (fun t => τ (v458770 t)) t ξ) =
      fun k => fderiv ℝ (fun t => v458770 t k) t ξ := fun t ξ => by
    have d := w255866.differentiable (by simp) t
    have c := w247764 (T := fun t => τ (v458770 t)) (w464246 _ (w975152 t).1).differentiableAt d ξ
    rw [← c.2, ← ContinuousLinearMap.add_apply, ← fderiv_fun_add d c.1, funext fun t => (hτ t).2.2.1,
      show fderiv ℝ (fun t => v458770 t) t = _ from fderiv_pi fun p => (w613966 p).differentiable (by simp) t]
    rfl
  refine ⟨_, w255866, fun t => ⟨(w975152 t).1, (hτ t).2.2.1⟩, ?_, fun t ξ => w494553 (hf _ (w975152 t).1) ?_, fun t ξ Λ w459173 h1 h2 h3 => ?_⟩
  · rintro p ⟨⟨s1, -⟩, s2, ν, d, a1, a2, a3, w560602, w531508, w142267, a7⟩
    have sp : sym (w074208 p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => w576719 _ h) fun h =>
      (w437025 _ i j).trans ((w576719 _ h).trans (s1.apply i j))
    have u : w055914 ν := ⟨a1, a2, fun i j => by
      rcases lt_trichotomy i j with h | rfl | h
      exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
    have w253539 : ∀ i j, w580876 (w074208 p) i j = w639108 ν d i j := fun i j => by
      rw [w580876, sp, ← w587114, ← a7]; rfl
    have w702372 := w792595 u w560602 fun i j _ => w253539 i j
    obtain ⟨t0, w747348, w583709, w462446⟩ := w959180 (Y := w580876 (w074208 p)) (η := 0) (fun q => (w074208 p q).re)
      (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 w560602 w531508 w142267 (fun i => by linarith [w560602 i]) fun i j h => by simp [w702372 i j h]
    have e := w782370 w747348 w462446
    have w909415 : w074208 p ∈ w583508 g := (w058890 (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
    have nb : w074208 p + ψ (w074208 p) ∈ closedBall (v458770 t0) (1 / (o153732 g : ℝ) ^ 4) := by
      rw [e, mem_closedBall, dist_self_add_left]; exact w942729 _ w909415
    have dl : ∀ i, 8 * (o153732 g * (1 / (o153732 g : ℝ) ^ 4)) ≤ d i := fun i => by
      have := (w972652 t0).one i
      simp only [w583709, w702372 i i le_rfl, a1, mul_one] at this
      refine le_of_mul_le_mul_left ?_ w314287
      have k : 0 < (o153732 g : ℝ) ^ 2 * (1 / (o153732 g : ℝ) ^ 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right cN (w560602 i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (o153732 g : ℝ) ^ 2 by nlinarith) k.le]
    have η := mul_le_mul_of_nonneg_right w570428 e0.le
    obtain ⟨t, c1, -, w915672⟩ := w959180 (Y := w580876 (w074208 p + ψ (w074208 p))) (fun q => ((w074208 p + ψ (w074208 p)) q).re) (fun q => by
        have w456038 := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans (w942729 _ w909415))
        have w475049 : 1 / (o153732 g : ℝ) ^ 4 < 1 / 2 := one_div_lt_one_div_of_lt two_pos
          (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
        rw [Pi.add_apply, add_re]
        exact (abs_add_le _ _).trans_lt (by linarith [show |(w074208 p q).re| ≤ 1 / 2 from s2 _ _])) a1 a3 w560602 w531508 w142267 dl
      fun i j h => (w070292 u dl (by positivity) e0.le (fun i j h => by rw [← w253539, ← w462446 i j h]; exact w283988 nb i j)
        (η.trans (by linarith [mul_pos w314287 e0])) i j h).trans η
    exact ⟨t, (congrArg sym ((hτ t).2.2.2 _ w909415 (w782370 c1 w915672).symm)).trans sp⟩
  · rw [key, map_sum, ← sum_add_distrib]
    simp only [map_smul, ← smul_add, hd _ _ (w975152 t).1]
    exact pi_eq_sum_univ' _
  · have k := key t ξ
    have w579066 : ∀ Δ, 0 ≤ w851052 (τ (v458770 t)) Δ := fun Δ => sum_nonneg fun _ _ => by positivity
    generalize fderiv ℝ (fun t => τ (v458770 t)) t ξ = Δ at k ⊢
    have w456038 := w854405 (w975152 t).1 (mul_nonneg e0.le (w579066 Δ)) (dp _ (w975152 t).1 Δ)
    have w475049 : w851052 (τ (v458770 t)) Δ ≤ w851052 (τ (v458770 t)) (Δ + fderiv ℂ ψ (τ (v458770 t)) Δ) + w851052 (τ (v458770 t)) (fderiv ℂ ψ (τ (v458770 t)) Δ) := by
      simp only [w851052, ← sum_add_distrib, ← add_div]
      exact sum_le_sum fun p _ => div_le_div_of_nonneg_right (norm_le_add_norm_add _ _) (sq_nonneg _)
    have w303567 := w066814 (v := τ (v458770 t)) (Δ := fun k => fderiv ℝ (fun t => v458770 t k) t ξ) (a := (o153732 g : ℝ) ^ 5 * Λ)
      (by positivity) fun p => by
        have w309973 : ∀ {f : w920401.w523590 (w632472 g)} {D}, f ∈ w920401.W (w129794 g) ^ D → DifferentiableAt ℝ f t := fun h =>
          ((w701703 (w311921 g).2 h).differentiable (by simp)) t
        refine (w195244 (x := w351761 p) (w309973 (w885231 (w775191 (.inl p)))) (w309973 (v121055 (List.subset_append_right _ (w556393 g))
          (w566760 p.1.1 p.1.2)))).trans ((add_le_add (h1 p) (w269533 h2 h3 _ _)).trans ?_)
        have g1 := (w972652 t).one p.1.1
        have m : 4 ^ g * w396367 p.1.1 t ≤ (o153732 g : ℝ) ^ 2 * min (w580876 (τ (v458770 t)) p.1.1 p.1.1) (w580876 (τ (v458770 t)) p.1.2 p.1.2) := by
          have : ∀ j, p.1.1 ≤ j → 4 ^ g * w396367 p.1.1 t ≤ (o153732 g : ℝ) ^ 2 * w580876 (τ (v458770 t)) j j := fun j hj => by
            have w087246 := mul_le_mul_of_nonneg_left ((w972652 t).le _ j hj) (zero_le_one.trans c1)
            have w105579 := mul_le_mul_of_nonneg_left ((w975152 t).2 j) (sq_nonneg (o153732 g : ℝ))
            have w358612 := mul_le_mul_of_nonneg_right (show 2 * ((4 : ℝ) ^ g * 4 ^ g) ≤ (o153732 g : ℝ) ^ 2 by nlinarith) ((w972652 t).pos j).le
            linarith
          rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
          exact le_min (this _ le_rfl) (this _ p.2)
        generalize 4 ^ g * w396367 p.1.1 t = A at g1 m ⊢
        generalize min (w580876 (τ (v458770 t)) p.1.1 p.1.1) (w580876 (τ (v458770 t)) p.1.2 p.1.2) = y at m ⊢
        have w087246 := mul_le_mul_of_nonneg_right (one_le_pow₀ g1 (n := 2)) w459173
        have w105579 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans g1) m 2) w459173
        have w358612 := mul_le_mul w684781 w105579 (by positivity) w314287.le
        linarith
    rw [k] at w475049
    rw [mul_left_comm] at w456038
    linarith [le_of_mul_le_mul_left w456038 e0]

end w299695.w061498
