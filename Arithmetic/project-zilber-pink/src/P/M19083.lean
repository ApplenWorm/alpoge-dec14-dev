import P.M48647

set_option autoImplicit false
namespace w399838.w930260.w844347
open w810138 Metric

theorem w932331 (L : ℕ) (l : Fin L) : ‖ex (((l : ℕ) : ℂ) / (L : ℂ))‖ = 1 := by
  unfold ex
  have h : ((l : ℕ) : ℂ) / (L : ℂ) = ((((l : ℕ) : ℝ) / L : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem w648123 (w984112 : w345465) (m L : ℕ) (hL : 0 < L) (ρ S : ℝ)
    (hρ : 0 < ρ) (w337119 : ρ ≤ 1 / 2) (F : (Fin m → ℂ) → ℂ)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 2))
    (hS : ∀ z ∈ Metric.ball (0 : Fin m → ℂ) 2, ‖F z‖ ≤ S)
    (h0 : ∀ l : Fin m → Fin L, F (fun i => (ρ : ℂ) * ex (((l i : ℕ) : ℂ) / (L : ℂ))) = 0) :
    ∀ z : Fin m → ℂ, (∀ i, ‖z i‖ ≤ ρ) → ‖F z‖ ≤ (6 * L) ^ m * (4 * ρ ^ L * S) := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by simp))
  have hT : 0 ≤ 4 * ρ ^ L * S := by positivity
  have key : ∀ k, k ≤ m → ∀ z : Fin m → ℂ, (∀ i : Fin m, (i : ℕ) < k → ‖z i‖ ≤ ρ) →
      (∀ i : Fin m, k ≤ (i : ℕ) → ∃ l : Fin L, z i = (ρ : ℂ) * ex (((l : ℕ) : ℂ) / (L : ℂ))) →
      ‖F z‖ ≤ (6 * L) ^ k * (4 * ρ ^ L * S) := by
    intro k
    induction k with
    | zero =>
      intro _ z _ hg
      choose l hl using fun i : Fin m => hg i (Nat.zero_le _)
      have hz : z = fun i => (ρ : ℂ) * ex (((l i : ℕ) : ℂ) / (L : ℂ)) := funext hl
      rw [hz, h0]
      simpa using hT
    | succ k ih =>
      intro hk z hd hg
      set j : Fin m := ⟨k, hk⟩ with hj
      have hball : ∀ t : ℂ, ‖t‖ < 2 → Function.update z j t ∈ Metric.ball (0 : Fin m → ℂ) 2 := by
        intro t ht
        rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
        intro i
        by_cases hij : i = j
        · subst hij
          simpa using ht
        · rw [Function.update_of_ne hij]
          have w713276 : (i : ℕ) ≠ k := fun h => hij (Fin.ext h)
          rcases lt_or_gt_of_ne w713276 with h | h
          · linarith [hd i (by omega)]
          · obtain ⟨l, hl⟩ := hg i (by omega)
            rw [hl, norm_mul, w932331, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
            linarith
      have w500772 : Differentiable ℂ (fun t : ℂ => Function.update z j t) := by
        rw [differentiable_pi]
        intro i
        by_cases h : i = j
        · subst h
          simp
        · simp [Function.update_of_ne h]
      have hdiff : DifferentiableOn ℂ (fun t => F (Function.update z j t)) (Metric.ball 0 2) :=
        hF.comp w500772.differentiableOn fun t ht => hball t (by simpa using ht)
      have w494155 : ∀ l : Fin L,
          ‖F (Function.update z j ((ρ : ℂ) * ex (((l : ℕ) : ℂ) / (L : ℂ))))‖ ≤
            (6 * L) ^ k * (4 * ρ ^ L * S) := by
        intro l
        refine ih (by omega) _ (fun i hi => ?_) (fun i hi => ?_)
        · have hij : i ≠ j := fun h => by rw [h] at hi; simp [hj] at hi
          rw [Function.update_of_ne hij]
          exact hd i (by omega)
        · by_cases hij : i = j
          · subst hij
            exact ⟨l, by simp⟩
          · rw [Function.update_of_ne hij]
            have w713276 : (i : ℕ) ≠ k := fun h => hij (Fin.ext h)
            exact hg i (by omega)
      have w137697 := w984112 (fun t => F (Function.update z j t)) L ρ S ((6 * L) ^ k * (4 * ρ ^ L * S))
        hL hρ w337119 hdiff (fun t ht => hS _ (hball t (by simpa using ht))) w494155 (z j)
        (hd j (by simp [hj]))
      simp only [Function.update_eq_self] at w137697
      have w862522 : (1 : ℝ) ≤ (L : ℝ) * (6 * L) ^ k := by
        have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
        exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (by linarith))
      calc ‖F z‖ ≤ 5 * L * ((6 * L) ^ k * (4 * ρ ^ L * S)) + 4 * ρ ^ L * S := w137697
        _ ≤ 5 * L * ((6 * L) ^ k * (4 * ρ ^ L * S)) + L * (6 * L) ^ k * (4 * ρ ^ L * S) := by
          nlinarith [mul_le_mul_of_nonneg_right w862522 hT]
        _ = (6 * L) ^ (k + 1) * (4 * ρ ^ L * S) := by ring
  intro z hz
  exact key m le_rfl z (fun i _ => hz i) (fun i hi => absurd i.isLt (by omega))

theorem v032406 (t : ℕ) (h : 9 ≤ t) : 6 * (t * t) ≤ 2 ^ t := by
  induction t, h using Nat.le_induction with
  | base => norm_num
  | succ t h ih => rw [pow_succ]; nlinarith
theorem w746703 (n e : ℕ) (l : e ≤ n) (m : ℕ) : ∃ E : Finset (Fin e → ℂ), ↑E ⊆ ball (0 : Fin e → ℂ) 1 ∧
    E.card ≤ ((n + 9) * (n + 9)) ^ n * (m + 1) ^ e ∧ ∀ (f : (Fin e → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f (ball 0 1) → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ ball 0 1, ‖f x‖ ≤ s) → ∀ x, ‖x‖ ≤ 1 / 4 → ‖f x‖ ≤ s * (1 / 2) ^ m := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, t = (e + 9) * (m + 1) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (e + 1) * t := ⟨_, rfl⟩
  have t1 : e + 9 ≤ t := by nlinarith
  have t2 : m + 2 ≤ t := by nlinarith
  have w763331 : 0 < L := hL ▸ Nat.mul_pos e.succ_pos (by omega)
  have L1 : (6 * L) ^ e * (4 * 2 ^ m) ≤ 2 ^ L := by
    rw [show 2 ^ L = (2 ^ t) ^ e * 2 ^ t by rw [← pow_succ, ← pow_mul', hL]]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_trans (Nat.mul_le_mul_left 6 (hL ▸ Nat.mul_le_mul_right t (by omega))) (v032406 t (by omega))) e)
      (le_trans (by rw [pow_add]; omega) (Nat.pow_le_pow_right two_pos t2))
  have h2 : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
  have b : ∀ z ∈ ball (0 : Fin e → ℂ) 2, (2⁻¹ : ℂ) • z ∈ ball (0 : Fin e → ℂ) 1 := fun z w020316 => by
    rw [mem_ball_zero_iff] at w020316 ⊢
    rw [norm_smul, h2]; linarith
  refine ⟨Finset.univ.image fun l : Fin e → Fin L => (2⁻¹ : ℂ) • fun i => ((1 / 2 : ℝ) : ℂ) * ex (((l i : ℕ) : ℂ) / (L : ℂ)), fun x o => ?_,
    Finset.card_image_le.trans ?_, fun f s d z q x p => ?_⟩
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 o
    refine b _ (mem_ball_zero_iff.2 ((pi_norm_lt_iff two_pos).2 fun i => ?_))
    rw [norm_mul, w932331, Complex.norm_real]; norm_num
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hL, ht, ← mul_assoc, mul_pow]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) e).trans (Nat.pow_le_pow_right (by positivity) l))
  have s0 := (norm_nonneg _).trans (q 0 (mem_ball_self one_pos))
  have := w648123 w919504 e L w763331 (1 / 2) s one_half_pos le_rfl (fun z => f ((2⁻¹ : ℂ) • z))
    (d.comp (by fun_prop) b) (fun z o => q _ (b z o)) (fun l => z _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))) ((2 : ℂ) • x) fun i => by
      rw [Pi.smul_apply, norm_smul, Complex.norm_two]; linarith [norm_le_pi_norm x i]
  rw [inv_smul_smul₀ two_ne_zero] at this
  have L2 : (6 * (L : ℝ)) ^ e * (4 * 2 ^ m) ≤ 2 ^ L := by exact_mod_cast L1
  have w556393 : (6 * (L : ℝ)) ^ e * (4 * (1 / 2) ^ L) ≤ (1 / 2) ^ m := by
    rw [one_div, inv_pow, inv_pow, ← mul_assoc, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_assoc]
    exact L2
  linarith [mul_le_mul_of_nonneg_left w556393 s0]
end w399838.w930260.w844347
