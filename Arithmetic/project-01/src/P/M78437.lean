import Mathlib
import P.M18561

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.A.w652463

open Complex Metric

theorem w611725 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (K : ℕ) (K0 : ℝ) (hK0 : 1 ≤ K0)
    (hS : ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, w046811 l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖w046811 l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), w046811 k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1))
    (μ1 : ℕ) (w525533 : ℝ)
    (hB : ∀ v : Fin ((δ + 1) * (K + 1)) → ℂ, ∀ ζ ∈ ({0} : Set ℂ),
      (v ≠ 0 → w214664 μ1 w525533 (1 / 4) (fun u => ∑ j, v j * w296653 δ K j u) ζ) ∧
        ∃ l ≤ μ1, ‖v‖ ≤ w525533 * ‖w046811 l (fun u => ∑ j, v j * w296653 δ K j u) ζ‖)
    (w : Fin (δ + 1) → Fin N → ℂ) (hw : ∃ u ∈ v017302, w806145 g w u ≠ 0)
    (ζ : ℂ) (hζ : 3 / 4 ≤ ζ.im)
    (w094685 : Real.exp 2 * ‖w221971 ζ‖ ≤ 1 / 4)
    (w423175 : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖w221971 ζ‖ * |w525533| * 4 ^ μ1 ≤ 1 / 2) :
    w214664 μ1 (2 * w525533 + 1) (1 / 4) (w806145 g w) ζ := by
  obtain ⟨w', hw'⟩ := w756418 g w ζ
  set q0 := w221971 ζ with w190203
  set Q := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with w821773
  have w698284 : q0 ≠ 0 := Complex.exp_ne_zero _
  have w975906 : 0 < ‖q0‖ := norm_pos_iff.2 w698284
  have w146387 : 1 ≤ Q := Real.one_le_exp (by norm_num)
  have w842431 : ‖q0‖ ≤ 1 := by nlinarith
  have w463027 : 0 ≤ K0 := by linarith
  have w323949 : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two w463027)
    (by positivity))
  set x' : Fin ((δ + 1) * (K + 1)) → ℂ := fun i =>
    w046811 ((finProdFinEquiv.symm i).2 : ℕ) (w737268 g w' (finProdFinEquiv.symm i).1) 0 with hx'
  set x : Fin ((δ + 1) * (K + 1)) → ℂ := fun i => x' i * q0 ^ ((finProdFinEquiv.symm i).2 : ℕ)
    with hx
  set H : ℂ → ℂ := fun v => w806145 g w (ζ + v) with hH
  set E : ℂ → ℂ := fun v => ∑ i, x i * w296653 δ K i v with hE
  set M := ‖x'‖ with hM
  have w006910 : M * ‖q0‖ ^ K ≤ ‖x‖ := by
    have hp : 0 < ‖q0‖ ^ K := pow_pos w975906 K
    have h : M ≤ ‖x‖ / ‖q0‖ ^ K := by
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hp.le)).2 (fun i => ?_)
      rw [le_div_iff₀ hp]
      calc ‖x' i‖ * ‖q0‖ ^ K ≤ ‖x' i‖ * ‖q0‖ ^ ((finProdFinEquiv.symm i).2 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) w842431
              (Fin.is_le _)) (norm_nonneg _)
        _ = ‖x i‖ := by simp only [x, norm_mul, norm_pow]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
    rwa [le_div_iff₀ hp] at h
  have w639332 : ∀ j : Fin (δ + 1), ∀ l ≤ K, ‖w046811 l (fun q => ∑ k, w' j k * g k q) 0‖ ≤ M := by
    intro j l hl
    have h := norm_le_pi_norm x' (finProdFinEquiv (j, ⟨l, by omega⟩))
    simp only [x', Equiv.symm_apply_apply] at h
    exact h
  have w288221 : x ≠ 0 := by
    intro hx0
    obtain ⟨u, hu, hfu⟩ := hw
    apply hfu
    have w402477 : ∀ j, ∀ q ∈ ball (0 : ℂ) 1, ∑ k, w' j k * g k q = 0 := by
      intro j
      refine (hS (w' j)).1 (fun l hl => ?_)
      have h := congrFun hx0 (finProdFinEquiv (j, ⟨l, by omega⟩))
      simp only [x, x', Pi.zero_apply, Equiv.symm_apply_apply] at h
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ w698284)
    have hu2 : ζ + (u - ζ) = u := by ring
    have h := hw' (u - ζ)
    rw [hu2] at h
    rw [h]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hmem : q0 * w221971 (u - ζ) ∈ ball (0 : ℂ) 1 := by
      rw [w190203, ← w232222, hu2]
      exact w657218 hu
    simp only [w737268]
    rw [w402477 j _ hmem, mul_zero]
  obtain ⟨w024009, w079641, w667311, hxb⟩ := hB x 0 rfl
  obtain ⟨w169478, -, l1, w239942, -, w587153⟩ := w024009 w288221
  have w830699 : DifferentiableOn ℂ H (ball 0 (1 / 2)) :=
    (w906167 g hg w).comp (s := ball 0 (1 / 2)) (f := fun v => ζ + v) (by fun_prop)
      (fun v w573381 => w074445 hζ w573381)
  have w426862 : Differentiable ℂ E := by
    simp only [E, w296653, w221971]
    fun_prop
  have hT : ∀ t ∈ closedBall (0 : ℂ) (1 / 4), ‖H t - E t‖ ≤ C1 * ‖q0‖ * ‖x‖ := by
    intro t ht
    have ht' : ‖t‖ ≤ 1 / 4 := by simpa using ht
    have hee : ‖w221971 t‖ ≤ Q := by
      rw [w099071.w682405]
      apply Real.exp_le_exp.2
      have h1 := abs_le.1 (Complex.abs_im_le_norm t)
      have hpi := Real.pi_pos
      have w889066 := Real.pi_le_four
      nlinarith
    have hq : ‖q0 * w221971 t‖ ≤ Q * ‖q0‖ := by
      rw [norm_mul]
      nlinarith [norm_nonneg q0, norm_nonneg (w221971 t)]
    have hq4 : ‖q0 * w221971 t‖ ≤ 1 / 4 := by linarith
    have w553300 : E t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
        w046811 k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * w221971 t) ^ k := by
      simp only [E, w603073]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => w046811 k (fun q => ∑ k', w' j k' * g k' q) 0 *
        (q0 * w221971 t) ^ k) (K + 1)]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [x, x', Equiv.symm_apply_apply, mul_pow]
      rw [show w737268 g w' j = fun q => ∑ k', w' j k' * g k' q from rfl]
      ring
    have w757326 : H t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * w221971 t) := by
      simp only [H]
      rw [hw' t]
      rfl
    rw [w757326, w553300, ← Finset.sum_sub_distrib]
    have hj : ∀ j : Fin (δ + 1), ‖t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * w221971 t) -
        t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
          w046811 k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * w221971 t) ^ k‖ ≤
        2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
      intro j
      rw [← mul_sub, norm_mul, norm_pow]
      have h1 : ‖t‖ ^ (j : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      have hr := (hS (w' j)).2 M (norm_nonneg _) (w639332 j) (q0 * w221971 t) hq4
      have hKM : 0 ≤ 2 * (K0 * M) := mul_nonneg zero_le_two (mul_nonneg w463027 (norm_nonneg _))
      calc ‖t‖ ^ (j : ℕ) * ‖∑ k', w' j k' * g k' (q0 * w221971 t) - ∑ k ∈ Finset.range (K + 1),
            w046811 k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * w221971 t) ^ k‖
          ≤ 1 * (2 * (K0 * M) * (2 * ‖q0 * w221971 t‖) ^ (K + 1)) :=
            mul_le_mul h1 hr (norm_nonneg _) zero_le_one
        _ ≤ 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith) _) hKM
    calc _ ≤ ∑ j : Fin (δ + 1), 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j _ => hj j))
      _ = C1 * ‖q0‖ * (M * ‖q0‖ ^ K) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w821773]
          push_cast
          ring
      _ ≤ C1 * ‖q0‖ * ‖x‖ := mul_le_mul_of_nonneg_left w006910 (mul_nonneg w323949 (norm_nonneg _))
  have w416322 : DifferentiableOn ℂ (fun v => H v - E v) (ball 0 (1 / 2)) :=
    w830699.sub w426862.differentiableOn
  have hsplit : ∀ l, w046811 l H 0 = w046811 l E 0 + w046811 l (fun v => H v - E v) 0 := by
    intro l
    calc w046811 l H 0 = w046811 l (fun v => E v + (H v - E v)) 0 := by
          congr 1
          funext v
          ring
      _ = _ := w237421 isOpen_ball (mem_ball_self (by norm_num)) w426862.differentiableOn w416322 l
  set τ := C1 * ‖q0‖ * ‖x‖ with hτ
  have w236722 : ∀ l, ‖w046811 l (fun v => H v - E v) 0‖ * (1 / 4) ^ l ≤ τ := by
    intro l
    refine w099071.A.w010748 _ 0 (1 / 4) _ (by norm_num) ?_ hT l
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact w416322.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨w222901, hls, hmax⟩ := Finset.exists_max_image (Finset.range (μ1 + 1))
    (fun l => ‖w046811 l H 0‖ * (1 / 4 : ℝ) ^ l) ⟨0, by simp⟩
  set m := ‖w046811 w222901 H 0‖ * (1 / 4 : ℝ) ^ w222901 with hm
  have w076789 : ∀ l ≤ μ1, ‖w046811 l E 0‖ * (1 / 4 : ℝ) ^ l ≤ m + τ := by
    intro l hl
    have h1 : w046811 l E 0 = w046811 l H 0 - w046811 l (fun v => H v - E v) 0 := by
      rw [hsplit l]
      ring
    rw [h1]
    have hp : 0 ≤ (1 / 4 : ℝ) ^ l := by positivity
    calc ‖w046811 l H 0 - w046811 l (fun v => H v - E v) 0‖ * (1 / 4) ^ l
        ≤ (‖w046811 l H 0‖ + ‖w046811 l (fun v => H v - E v) 0‖) * (1 / 4) ^ l :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) hp
      _ = ‖w046811 l H 0‖ * (1 / 4) ^ l + ‖w046811 l (fun v => H v - E v) 0‖ * (1 / 4) ^ l := by ring
      _ ≤ m + τ := add_le_add (hmax l (Finset.mem_range.2 (by omega))) (w236722 l)
  have hmt : 0 ≤ m + τ := le_trans (by positivity) (w076789 0 (Nat.zero_le _))
  have hx2 : ‖x‖ ≤ w525533 * 4 ^ μ1 * (m + τ) := by
    have h4 : ‖w046811 w079641 E 0‖ ≤ (m + τ) * 4 ^ μ1 := by
      have ha := w076789 w079641 w667311
      have w462571 : (4 : ℝ) ^ w079641 ≤ 4 ^ μ1 := pow_le_pow_right₀ (by norm_num) w667311
      calc ‖w046811 w079641 E 0‖ = ‖w046811 w079641 E 0‖ * (1 / 4 : ℝ) ^ w079641 * 4 ^ w079641 := by
            rw [mul_assoc, ← mul_pow]
            norm_num
        _ ≤ (m + τ) * 4 ^ w079641 := mul_le_mul_of_nonneg_right ha (by positivity)
        _ ≤ (m + τ) * 4 ^ μ1 := mul_le_mul_of_nonneg_left w462571 hmt
    calc ‖x‖ ≤ w525533 * ‖w046811 w079641 E 0‖ := hxb
      _ ≤ w525533 * ((m + τ) * 4 ^ μ1) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = w525533 * 4 ^ μ1 * (m + τ) := by ring
  have w770460 : τ ≤ m := by
    have h1 : τ ≤ C1 * ‖q0‖ * (w525533 * 4 ^ μ1 * (m + τ)) :=
      mul_le_mul_of_nonneg_left hx2 (mul_nonneg w323949 (norm_nonneg _))
    rw [abs_of_pos (by linarith : (0 : ℝ) < w525533)] at w423175
    have h3 : (C1 * ‖q0‖ * w525533 * 4 ^ μ1) * (m + τ) ≤ 1 / 2 * (m + τ) :=
      mul_le_mul_of_nonneg_right w423175 hmt
    have h2 : C1 * ‖q0‖ * (w525533 * 4 ^ μ1 * (m + τ)) = (C1 * ‖q0‖ * w525533 * 4 ^ μ1) * (m + τ) := by ring
    linarith
  have w155656 : 0 < m := by
    by_contra hle
    have hle' : m ≤ 0 := not_lt.1 hle
    have hx0 : ‖x‖ ≤ 0 := le_trans hx2 (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith) (by positivity)) (by linarith))
    exact w288221 (norm_le_zero_iff.1 hx0)
  have w713276 : w046811 w222901 H 0 ≠ 0 := by
    intro h0
    rw [hm, h0, norm_zero, zero_mul] at w155656
    exact lt_irrefl _ w155656
  have w039027 : w214664 μ1 (2 * w525533 + 1) (1 / 4) H 0 := by
    refine ⟨by linarith, ?_, w222901, by simpa [Nat.lt_succ_iff] using hls, w713276, fun t ht => ?_⟩
    · rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
      exact w830699
    · have w553300 : ‖E t‖ ≤ w525533 * (m + τ) := by
        calc ‖E t‖ ≤ w525533 * ‖w046811 l1 E 0‖ * (1 / 4) ^ l1 := w587153 t ht
          _ = w525533 * (‖w046811 l1 E 0‖ * (1 / 4) ^ l1) := by ring
          _ ≤ w525533 * (m + τ) := mul_le_mul_of_nonneg_left (w076789 l1 w239942) (by linarith)
      have hsum : ‖H t‖ ≤ ‖E t‖ + ‖H t - E t‖ := by
        calc ‖H t‖ = ‖E t + (H t - E t)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have h3 : w525533 * (m + τ) ≤ w525533 * (2 * m) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 := hT t ht
      calc ‖H t‖ ≤ (2 * w525533 + 1) * m := by nlinarith
        _ = (2 * w525533 + 1) * ‖w046811 w222901 H 0‖ * (1 / 4) ^ w222901 := by rw [hm]; ring
  exact w254536 w039027

end w099071.A.w652463

namespace w099071.A

open Complex Metric w099071.A.w652463

theorem w171057 : w099071.A.w791640 := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := w319929 g hg
  obtain ⟨μ1, w525533, hB⟩ := w099071.A.w414593 ((δ + 1) * (K + 1)) (w296653 δ K) {v : ℂ | -1 < v.im} {0}
    (1 / 4) w624045 w013511 (fun i => (w407965 δ K i).differentiableOn) isCompact_singleton
    (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact w198399) (w404053 δ K)
  set Q : ℝ := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with w821773
  set D : ℝ := 4 * Q + 2 * C1 * |w525533| * 4 ^ μ1 + 1 with hD
  have w463027 : 0 ≤ K0 := by linarith
  have w323949 : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two w463027)
    (by positivity))
  have w307765 : 0 < Q := Real.exp_pos _
  have hX : 0 ≤ 2 * C1 * |w525533| * 4 ^ μ1 := by positivity
  have w348293 : 0 < D := by linarith
  set r1 : ℝ := D⁻¹ with hr1
  have w467329 : 0 < r1 := inv_pos.2 w348293
  set S : ℝ := -Real.log r1 / (2 * Real.pi) with w677583
  obtain ⟨μ2, w607539, hC⟩ := w099071.A.w663006 ((δ + 1) * N) (w887369 (δ := δ) g) v017302 (w176945 S) (1 / 4)
    w099071.A.w567072.w755986 w448661 (w053261 g hg) (w733890 S) (by norm_num) (by norm_num)
    (fun ζ hζ => w042870 S hζ)
  refine ⟨max μ1 μ2, max (2 * w525533 + 1) w607539, fun w hw ζ hζ => ?_⟩
  obtain ⟨w640889, w584730, w588651⟩ := hζ
  by_cases w740289 : ‖w221971 ζ‖ ≤ r1
  · have w814094 : ‖w221971 ζ‖ * D ≤ 1 := by
      calc ‖w221971 ζ‖ * D ≤ r1 * D := mul_le_mul_of_nonneg_right w740289 w348293.le
        _ = 1 := inv_mul_cancel₀ w348293.ne'
    have hn := norm_nonneg (w221971 ζ)
    have w094685 : Real.exp 2 * ‖w221971 ζ‖ ≤ 1 / 4 := by
      have : ‖w221971 ζ‖ * (4 * Q) ≤ ‖w221971 ζ‖ * D := mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ]
      linarith
    have w423175 : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖w221971 ζ‖ * |w525533| * 4 ^ μ1 ≤ 1 / 2 := by
      have : ‖w221971 ζ‖ * (2 * C1 * |w525533| * 4 ^ μ1) ≤ ‖w221971 ζ‖ * D :=
        mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ, ← w821773]
      nlinarith
    exact w099071.A.w045430 _ _ _ _ _ _ _
      (w611725 g hg K K0 hK0 hS μ1 w525533 hB w hw ζ w588651 w094685 w423175) (le_max_left _ _)
      (le_max_left _ _)
  · have hlt : r1 < Real.exp (-2 * Real.pi * ζ.im) := by
      rw [← w099071.w682405]
      exact lt_of_not_ge w740289
    have w463900 : Real.log r1 < -2 * Real.pi * ζ.im := by
      have := Real.log_lt_log w467329 hlt
      rwa [Real.log_exp] at this
    have hpi := Real.pi_pos
    have hK : ζ ∈ w176945 S := by
      refine ⟨w640889, w584730, w588651, ?_⟩
      rw [w677583, le_div_iff₀ (by positivity)]
      linarith
    have hw' : ∃ u ∈ v017302, ∑ p, w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
        w887369 (δ := δ) g p u ≠ 0 := by
      obtain ⟨u, hu, h⟩ := hw
      exact ⟨u, hu, by rwa [w078608]⟩
    have h := hC _ hw' ζ hK
    simp only [w078608] at h
    exact w099071.A.w045430 _ _ _ _ _ _ _ h (le_max_right _ _) (le_max_right _ _)

end w099071.A
