import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.w945029
open Metric Complex Finset Set

theorem v259673 {η M : ℝ} (hη : 0 < η) (hM : 0 < M) : ∃ (N : ℕ) (s : ℕ → ℂ) (w : ℕ → ℂ → ℂ), (∀ m, s m ∈ ball (0 : ℂ) 2 ∧
    DifferentiableOn ℂ (w m) (ball 0 1)) ∧ ∀ z ∈ ball (0 : ℂ) 1, ∑ m ∈ range N, ‖w m z‖ ≤ 3 ∧ ∀ φ : ℂ → ℂ,
      DifferentiableOn ℂ φ (ball 0 2) → (∀ s ∈ ball (0 : ℂ) 2, ‖φ s‖ ≤ M) → ‖φ z - ∑ m ∈ range N, w m z * φ (s m)‖ ≤ η := by
  have p0 := Real.two_pi_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / min (1 / 8) (η / (96 * M)))
  have w314287 : (0 : ℝ) < N := lt_trans (by positivity) hN
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 2 * Real.pi / N := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  rw [div_lt_comm₀ (by positivity) w314287, ← hh, lt_min_iff, lt_div_iff₀ (by positivity : 0 < 96 * M)] at hN
  have n : ∀ θ, ‖circleMap 0 (3 / 2) θ‖ = 3 / 2 := fun θ => by rw [norm_circleMap_zero]; norm_num
  have w278090 : ∀ z ∈ ball (0 : ℂ) 1, ∀ θ, 1 / 2 ≤ ‖circleMap 0 (3 / 2) θ - z‖ := fun z hz θ => by
    linarith [norm_sub_norm_le (circleMap 0 (3 / 2) θ) z, n θ, mem_ball_zero_iff.1 hz]
  refine ⟨N, fun m => circleMap 0 (3 / 2) (m * h), fun m z => (N : ℂ)⁻¹ * (circleMap 0 (3 / 2) (m * h) *
    (circleMap 0 (3 / 2) (m * h) - z)⁻¹), fun m => ⟨by rw [mem_ball_zero_iff, n]; norm_num, (((differentiableOn_id.const_sub _).inv
      fun z hz => norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (w278090 z hz _))).const_mul _).const_mul _⟩, fun z hz => ⟨?_, fun φ d b => ?_⟩⟩
  · refine (sum_le_card_nsmul _ _ ((N : ℝ)⁻¹ * 3) fun m _ => ?_).trans (by simp [w314287.ne'])
    rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_natCast, n]
    gcongr
    linarith [inv_anti₀ (by norm_num) (w278090 z hz (m * h))]
  let g := fun s : ℂ => s * (s - z)⁻¹ * φ s
  have L : ∀ a θ, |θ - a| ≤ h → ContinuousAt g (circleMap 0 (3 / 2) a) ∧
      ‖g (circleMap 0 (3 / 2) θ) - g (circleMap 0 (3 / 2) a)‖ ≤ η := fun a θ l => by
    have u : ∀ s ∈ ball (circleMap 0 (3 / 2) a) (1 / 4), s ∈ ball (0 : ℂ) 2 ∧ 1 / 4 ≤ ‖s - z‖ := fun s hs => by
      rw [mem_ball_iff_norm] at hs
      exact ⟨mem_ball_zero_iff.2 (by linarith [norm_sub_norm_le s (circleMap 0 (3 / 2) a), n a]), by
        linarith [norm_sub_le_norm_sub_add_norm_sub (circleMap 0 (3 / 2) a) s z, w278090 z hz a, norm_sub_rev s (circleMap 0 (3 / 2) a)]⟩
    have D : DifferentiableOn ℂ g (ball (circleMap 0 (3 / 2) a) (1 / 4)) := (differentiableOn_id.mul ((differentiableOn_id.sub_const
      z).inv fun s hs => norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (u s hs).2))).mul (d.mono fun s hs => (u s hs).1)
    have B : ∀ s ∈ ball (circleMap 0 (3 / 2) a) (1 / 4), ‖g s‖ ≤ 2 * (1 / 4)⁻¹ * M := fun s hs => by
      rw [norm_mul, norm_mul, norm_inv]
      gcongr
      exacts [(mem_ball_zero_iff.1 (u s hs).1).le, (u s hs).2, b s (u s hs).1]
    have t : dist (circleMap 0 (3 / 2) θ) (circleMap 0 (3 / 2) a) ≤ 3 / 2 * h :=
      ((lipschitzWith_circleMap 0 (3 / 2)).dist_le_mul θ a).trans (mul_le_mul (by simp) l dist_nonneg (by norm_num))
    have := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 16 * M) D (fun s hs => by
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le (g s) (g (circleMap 0 (3 / 2) a)), B s hs, B _ (mem_ball_self (by norm_num))])
      (z := circleMap 0 (3 / 2) θ) (mem_ball.2 (by linarith))
    exact ⟨(D.differentiableAt (ball_mem_nhds _ (by norm_num))).continuousAt, dist_eq_norm (g _) _ ▸
      this.trans ((mul_le_mul_of_nonneg_left t (by positivity)).trans (by linarith))⟩
  have c : Continuous fun θ => g (circleMap 0 (3 / 2) θ) := continuous_iff_continuousAt.2 fun θ =>
    (L θ θ (by simp [h0.le])).1.comp (continuous_circleMap _ _).continuousAt
  have e := (d.diffContOnCl_ball (closedBall_subset_ball (show (3 / 2 : ℝ) < 2 by norm_num))).circleIntegral_sub_inv_smul
    (ball_subset_ball (by norm_num) hz)
  have e' : ∫ θ in (0 : ℕ) * h..N * h, g (circleMap 0 (3 / 2) θ) = (N * h : ℝ) * φ z := by
    rw [show N * h = 2 * Real.pi by rw [hh]; field_simp, Nat.cast_zero, zero_mul]
    refine mul_left_cancel₀ I_ne_zero (Eq.trans ?_ (e.trans (by push_cast; rw [smul_eq_mul]; ring)))
    rw [← intervalIntegral.integral_const_mul, circleIntegral]
    exact congrArg (intervalIntegral · _ _ _) (funext fun θ => by simp only [g, deriv_circleMap, smul_eq_mul]; ring)
  have w966260 : (N : ℂ) ≠ 0 := by exact_mod_cast w314287.ne'
  refine le_of_mul_le_mul_left ?_ (mul_pos w314287 h0)
  rw [← Complex.norm_of_nonneg (mul_pos w314287 h0).le, ← norm_mul, mul_sub, ← e', ← intervalIntegral.sum_integral_adjacent_intervals
    (a := fun m : ℕ => m * h) fun _ _ => c.intervalIntegrable _ _, mul_sum, ← sum_sub_distrib,
    Complex.norm_of_nonneg (mul_pos w314287 h0).le]
  refine (norm_sum_le_of_le _ (n := fun _ => η * h) fun m _ => ?_).trans (by simp; linarith)
  have q : ((m + 1 : ℕ) : ℝ) * h - m * h = h := by push_cast; ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := m * h) (b := (m + 1 : ℕ) * h) fun θ hθ => (L (m * h) θ (by
    rw [uIoc_of_le (by linarith)] at hθ
    exact abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)).2
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const, q,
    abs_of_pos h0] at this
  refine le_trans (le_of_eq (congrArg norm (congrArg₂ _ rfl ?_))) this
  simp only [g, real_smul]
  push_cast
  field_simp

theorem w628094 (e : ℕ) {δ : ℝ} (hδ : 0 < δ) (Ψ : (Fin e → ℂ) → ℂ) (b : ∀ x, ‖Ψ x‖ ≤ 1) (h : ∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
    DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) :
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ 3 ^ (e + 1) * δ := by
  obtain ⟨N, s, w, s1, s2⟩ := v259673 hδ (add_pos one_pos hδ)
  have pb : ∀ {r : ℝ} {x : Fin e → ℂ}, 0 < r → (x ∈ ball 0 r ↔ ∀ i, x i ∈ ball 0 r) := fun h => by simp [pi_norm_lt_iff h]
  suffices ∀ T : Finset (Fin e), ∀ y ∈ ball 0 2, ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧
      ∀ x ∈ ball 0 1, ‖Ψ (T.piecewise x y) - Φ x‖ ≤ 3 ^ (T.card + 1) * δ - 3 * δ by
    obtain ⟨Φ, d, l⟩ := this Finset.univ 0 (mem_ball_self two_pos)
    exact ⟨Φ, d, fun x hx => by have := l x hx; rw [Finset.piecewise_univ, card_fin] at this; linarith⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun y _ => ⟨fun _ => Ψ y, differentiableOn_const _, by simp⟩
  | insert j T o ih =>
    intro y hy
    choose Φ d l using fun m => ih (Function.update y j (s m)) ((pb two_pos).2 (Function.forall_update_iff y
      (fun _ a => a ∈ ball (0 : ℂ) 2) |>.2 ⟨(s1 m).1, fun i _ => (pb two_pos).1 hy i⟩))
    refine ⟨fun x => ∑ m ∈ range N, w m (x j) * Φ m x, DifferentiableOn.fun_sum fun m _ => ((s1 m).2.comp
      (differentiable_apply j).differentiableOn fun x hx => (pb one_pos).1 hx j).mul (d m), fun x hx => ?_⟩
    have xj := (pb one_pos).1 hx j
    obtain ⟨φ, p1, p2⟩ := h (T.piecewise x y) ((pb two_pos).2 fun i => by
      by_cases q : i ∈ T
      · rw [Finset.piecewise_eq_of_mem _ _ _ q]; exact ball_subset_ball one_le_two ((pb one_pos).1 hx i)
      · rw [Finset.piecewise_eq_of_notMem _ _ _ q]; exact (pb two_pos).1 hy i) j
    obtain ⟨w247127, w187560⟩ := s2 _ xj
    have a1 := p2 _ (ball_subset_ball one_le_two xj)
    have a2 := w187560 φ p1 fun t ht => (norm_le_norm_add_norm_sub _ _).trans (add_le_add (b _) (p2 t ht))
    have a3 : ‖∑ m ∈ range N, w m (x j) * φ (s m) - ∑ m ∈ range N, w m (x j) * Φ m x‖ ≤ 3 * (3 ^ (T.card + 1) * δ - 2 * δ) := by
      have u : ∀ m, ‖φ (s m) - Φ m x‖ ≤ 3 ^ (T.card + 1) * δ - 2 * δ := fun m => by
        have := l m x hx
        rw [← Finset.update_piecewise_of_notMem _ _ _ o] at this
        linarith [norm_sub_le_norm_sub_add_norm_sub (φ (s m)) _ (Φ m x) |>.trans (add_le_add (norm_sub_rev _ _).le this), p2 _ (s1 m).1]
      rw [← sum_sub_distrib]
      refine (norm_sum_le_of_le _ fun m _ => ?_).trans ((sum_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right w247127
        ((norm_nonneg _).trans (u 0))))
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (u m) (norm_nonneg _)
    rw [Finset.piecewise_insert, card_insert_of_notMem o, pow_succ]
    linarith [(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a1 ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add a2 a3)))]

theorem v113546 {G ι : Type} [TopologicalSpace G] {K : Set G} (hp : IsPreconnected K) (T : Finset ι) (U : ι → Set G)
    (hU : ∀ i, IsOpen (U i)) (w511153 : ∀ x ∈ K, ∃ i ∈ T, x ∈ U i) {v : G → ℂ} {ε : ℝ} (e0 : 0 ≤ ε)
    (h : ∀ i ∈ T, ∀ x ∈ K ∩ U i, ∀ p ∈ K ∩ U i, ‖v p - v x‖ ≤ ε) : ∀ o ∈ K, ∀ p ∈ K, ‖v p - v o‖ ≤ T.card * ε := fun o ho => by
  classical
  obtain ⟨i, hi, w354858⟩ := w511153 o ho
  obtain ⟨S, hS, w382937⟩ := (T.powerset.filter fun S => i ∈ S ∧ ∀ j ∈ S, ∀ p ∈ K ∩ U j, ‖v p - v o‖ ≤ S.card * ε).exists_max_image card
    ⟨{i}, by simpa [hi] using h i hi o ⟨ho, w354858⟩⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS w382937
  obtain ⟨s1, s2, w624511⟩ := hS
  intro p m
  suffices ∃ j ∈ S, p ∈ U j from let ⟨j, a, b⟩ := this
    (w624511 j a p ⟨m, b⟩).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card s1)) e0)
  by_contra n
  obtain ⟨q, w087246, w105579, w358612⟩ := hp (⋃ j ∈ S, U j) (⋃ j ∈ T \ S, U j) (isOpen_biUnion fun j _ => hU j) (isOpen_biUnion fun j _ => hU j)
    (fun x hx => let ⟨j, a, b⟩ := w511153 x hx; (em (j ∈ S)).imp (fun c => mem_iUnion₂.2 ⟨j, c, b⟩)
      fun c => mem_iUnion₂.2 ⟨j, Finset.mem_sdiff.2 ⟨a, c⟩, b⟩) ⟨o, ho, mem_iUnion₂.2 ⟨i, s2, w354858⟩⟩
    (let ⟨j, a, b⟩ := w511153 p m; ⟨p, m, mem_iUnion₂.2 ⟨j, Finset.mem_sdiff.2 ⟨a, fun c => n ⟨j, c, b⟩⟩, b⟩⟩)
  obtain ⟨a, a1, a2⟩ := mem_iUnion₂.1 w105579
  obtain ⟨b, w747348, w583709⟩ := mem_iUnion₂.1 w358612
  obtain ⟨w462446, w810668⟩ := Finset.mem_sdiff.1 w747348
  have := w382937 (insert b S) ⟨Finset.insert_subset w462446 s1, Finset.mem_insert_of_mem s2, fun j hj r hr => by
    rw [card_insert_of_notMem w810668]
    push_cast
    obtain rfl | hj := Finset.mem_insert.1 hj
    · linarith [norm_sub_le_norm_sub_add_norm_sub (v r) (v q) (v o), h j w462446 q ⟨w087246, w583709⟩ r hr, w624511 a a1 q ⟨w087246, a2⟩]
    · linarith [w624511 j hj r hr]⟩
  rw [card_insert_of_notMem w810668] at this
  omega
end w399838.w945029
