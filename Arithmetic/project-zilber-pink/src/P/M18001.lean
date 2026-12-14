import Mathlib
import P.M90262
import P.M88524

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.H.w828672

open Metric Finset


theorem v791119 {κ : Type} [Fintype κ] (m : ℕ) (hm : Fintype.card κ ≤ m) (ch : ℂ → κ → ℂ)
    (hd : DifferentiableOn ℂ ch (ball 0 1)) (hb : ∀ q ∈ ball (0 : ℂ) 1, ‖ch q‖ ≤ 2)
    (h0 : ‖ch 0‖ = 1) (wt : κ → ℝ) (W : ℝ) (hw1 : ∀ α, 1 ≤ wt α) (w293587 : ∀ α, wt α ≤ W)
    (α0 : κ)
    (hdom : ∀ α, α ≠ α0 → 8 * ((m : ℝ) + 1) * ‖ch 0 α‖ * wt α ≤ ‖ch 0 α0‖ * wt α0)
    (ρ : ℝ) (hρ : ρ ≤ 1 / (80 * ((m : ℝ) + 1) * W)) :
    ∃ ψ : κ → ℂ → ℂ, (∀ α, DifferentiableOn ℂ (ψ α) (ball 0 ρ)) ∧
      (∀ q ∈ ball (0 : ℂ) ρ, ∑ α, ‖ψ α q‖ ≤ 1 / 2) ∧
      ∀ q ∈ ball (0 : ℂ) ρ, ∀ Y : κ → ℂ,
        ‖Y α0 - ∑ α, ψ α q * Y α‖ ≤ 2 * ‖∑ α, ch q α * (wt α : ℂ) * Y α‖ := by
  classical
  set m' : ℝ := (m : ℝ) + 1 with hm'
  have w329179 : 1 ≤ m' := by rw [hm']; have := m.cast_nonneg (α := ℝ); linarith
  have w537358 : 1 ≤ W := (hw1 α0).trans (w293587 α0)
  have w546108 : 0 < W := by linarith
  have w653026 : ρ ≤ 1 := by
    refine hρ.trans ?_
    rw [div_le_one (by positivity)]
    nlinarith
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball w653026
  set M : ℝ := ‖ch 0 α0‖ * wt α0 with hM
  have w740289 : ∀ α, α ≠ α0 → ‖ch 0 α‖ * wt α ≤ M / (8 * m') := by
    intro α hα
    rw [le_div_iff₀ (by positivity)]
    have := hdom α hα
    linarith
  have w646646 : 0 ≤ M := by rw [hM]; exact mul_nonneg (norm_nonneg _) (by linarith [hw1 α0])
  have hM1 : 1 ≤ M := by
    rw [← h0]
    refine (pi_norm_le_iff_of_nonneg w646646).2 fun α => ?_
    by_cases hα : α = α0
    · subst hα
      rw [hM]
      exact le_mul_of_one_le_right (norm_nonneg _) (hw1 _)
    · have h1 := w740289 α hα
      have h2 : ‖ch 0 α‖ ≤ ‖ch 0 α‖ * wt α := le_mul_of_one_le_right (norm_nonneg _) (hw1 _)
      have h3 : M / (8 * m') ≤ M := div_le_self w646646 (by nlinarith)
      linarith
  have w838193 : ∀ q ∈ ball (0 : ℂ) 1, ∀ α, ‖ch q α - ch 0 α‖ ≤ 3 * ‖q‖ := by
    intro q hq α
    have hmaps : Set.MapsTo ch (ball (0 : ℂ) 1) (closedBall (ch 0) 3) := by
      intro q' hq'
      rw [mem_closedBall, dist_eq_norm]
      have h1 := hb q' hq'
      have h2 := hb 0 (mem_ball_self one_pos)
      calc ‖ch q' - ch 0‖ ≤ ‖ch q'‖ + ‖ch 0‖ := norm_sub_le _ _
        _ ≤ 3 := by rw [h0]; linarith
    have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hq
    rw [dist_eq_norm, dist_eq_norm, sub_zero, div_one] at hs
    calc ‖ch q α - ch 0 α‖ = ‖(ch q - ch 0) α‖ := by rw [Pi.sub_apply]
      _ ≤ ‖ch q - ch 0‖ := norm_le_pi_norm _ α
      _ ≤ 3 * ‖q‖ := hs
  have w337904 : ∀ q ∈ ball (0 : ℂ) ρ, ∀ α,
      ‖ch q α * (wt α : ℂ) - ch 0 α * (wt α : ℂ)‖ ≤ 1 / (20 * m') := by
    intro q hq α
    have w094685 := hsub hq
    have w840748 : ‖q‖ < ρ := by simpa using hq
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hw1 α])]
    have h1 := w838193 q w094685 α
    calc ‖ch q α - ch 0 α‖ * wt α ≤ (3 * ‖q‖) * W :=
          mul_le_mul h1 (w293587 α) (by linarith [hw1 α]) (by positivity)
      _ ≤ (3 * ρ) * W := by gcongr
      _ ≤ (3 * (1 / (80 * m' * W))) * W := by gcongr
      _ = 3 / (80 * m') := by field_simp
      _ ≤ 1 / (20 * m') := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have w619423 : ∀ q ∈ ball (0 : ℂ) ρ, 19 * M / 20 ≤ ‖ch q α0 * (wt α0 : ℂ)‖ := by
    intro q hq
    have h1 := w337904 q hq α0
    have h2 : ‖ch 0 α0 * (wt α0 : ℂ)‖ = M := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hw1 α0])]
    have h3 := norm_sub_norm_le (ch 0 α0 * (wt α0 : ℂ)) (ch q α0 * (wt α0 : ℂ))
    rw [norm_sub_rev] at h3
    have h4 : 1 / (20 * m') ≤ M / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have w800715 : ∀ q ∈ ball (0 : ℂ) ρ, ∀ α, α ≠ α0 →
      ‖ch q α * (wt α : ℂ)‖ ≤ 7 * M / (40 * m') := by
    intro q hq α hα
    have h1 := w337904 q hq α
    have h2 : ‖ch 0 α * (wt α : ℂ)‖ ≤ M / (8 * m') := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hw1 α])]
      exact w740289 α hα
    have h3 := norm_le_norm_add_norm_sub' (ch q α * (wt α : ℂ)) (ch 0 α * (wt α : ℂ))
    have h4 : 1 / (20 * m') ≤ M / (20 * m') := by gcongr
    have h5 : M / (8 * m') + M / (20 * m') = 7 * M / (40 * m') := by field_simp; ring
    linarith
  have w713276 : ∀ q ∈ ball (0 : ℂ) ρ, ch q α0 * (wt α0 : ℂ) ≠ 0 := by
    intro q hq h
    have := w619423 q hq
    rw [h, norm_zero] at this
    linarith
  refine ⟨fun α q => if α = α0 then 0 else -(ch q α * (wt α : ℂ)) / (ch q α0 * (wt α0 : ℂ)),
    ?_, ?_, ?_⟩
  · intro α
    by_cases hα : α = α0
    · simp only [hα, if_true]; exact differentiableOn_const 0
    · simp only [hα, if_false]
      have hc : ∀ β, DifferentiableOn ℂ (fun q => ch q β * (wt β : ℂ)) (ball 0 ρ) := fun β =>
        ((differentiableOn_pi.1 hd β).mono hsub).mul_const _
      exact ((hc α).neg).div (hc α0) (fun q hq => w713276 q hq)
  · intro q hq
    have w220495 : ∀ α, ‖(if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / (ch q α0 * (wt α0 : ℂ)))‖ ≤ 1 / (2 * m') := by
      intro α
      by_cases hα : α = α0
      · simp only [hα, if_true, norm_zero]; positivity
      · simp only [hα, if_false]
        rw [norm_div, norm_neg, div_le_iff₀ (by linarith [w619423 q hq])]
        have h1 := w800715 q hq α hα
        have h2 := w619423 q hq
        calc ‖ch q α * (wt α : ℂ)‖ ≤ 7 * M / (40 * m') := h1
          _ ≤ 1 / (2 * m') * (19 * M / 20) := by
              rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          _ ≤ 1 / (2 * m') * ‖ch q α0 * (wt α0 : ℂ)‖ := by gcongr
    calc ∑ α, ‖(if α = α0 then (0 : ℂ) else
          -(ch q α * (wt α : ℂ)) / (ch q α0 * (wt α0 : ℂ)))‖
        ≤ ∑ _α : κ, 1 / (2 * m') := Finset.sum_le_sum fun α _ => w220495 α
      _ = Fintype.card κ * (1 / (2 * m')) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ m' * (1 / (2 * m')) := by
          gcongr
          have : (Fintype.card κ : ℝ) ≤ m := by exact_mod_cast hm
          linarith
      _ = 1 / 2 := by field_simp
  · intro q hq Y
    set d0 := ch q α0 * (wt α0 : ℂ) with w579870
    have w274931 : d0 ≠ 0 := w713276 q hq
    have w036682 : d0 * (Y α0 - ∑ α, (if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / d0) * Y α) = ∑ α, ch q α * (wt α : ℂ) * Y α := by
      have w990265 : ∀ α, d0 * ((if α = α0 then (0 : ℂ) else -(ch q α * (wt α : ℂ)) / d0) * Y α)
          = (if α = α0 then d0 * Y α else 0) - ch q α * (wt α : ℂ) * Y α := by
        intro α
        by_cases hα : α = α0
        · subst hα; simp [w579870]
        · simp only [hα, if_false]; field_simp; ring
      rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl (fun α _ => w990265 α),
        Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ α0, if_pos (Finset.mem_univ _)]
      ring
    have hnorm : ‖d0‖ * ‖Y α0 - ∑ α, (if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / d0) * Y α‖ = ‖∑ α, ch q α * (wt α : ℂ) * Y α‖ := by
      rw [← norm_mul, w036682]
    have h1 := w619423 q hq
    have h2 : (1 : ℝ) / 2 ≤ ‖d0‖ := by rw [← w579870] at h1; linarith
    set E := ‖Y α0 - ∑ α, (if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / d0) * Y α‖
    have w076856 : 0 ≤ E := norm_nonneg _
    nlinarith

theorem w566385 (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (u : ℂ) (a b : Fin 8 → ℕ) :
    w708358 x lam u (a + b) = w708358 x lam u a * w708358 x lam u b := by
  simp only [w708358, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem w389858 (a : Fin 8 → ℂ) (T : ℝ) (h : ∀ j, ‖a j‖ ≤ T) (β : Fin 8 → ℕ) :
    ‖∏ j, a j ^ β j‖ ≤ T ^ (∑ j, β j) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h j) _

theorem v777704 (z δ' m : ℕ) (hz : 3 ≤ z) (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (T η ρ : ℝ)
    (U : Set ℂ) (t : ℂ → ℂ)
    (α0 : (J' : w998398 (z - 1)) → w955148 J'.1 δ') (ψ : (J' : w998398 (z - 1)) → w955148 J'.1 δ' → ℂ → ℂ)
    (w572745 : ∀ J' α, DifferentiableOn ℂ (ψ J' α) (ball 0 ρ))
    (w022619 : ∀ J', ∀ w ∈ ball (0 : ℂ) ρ, ∑ α, ‖ψ J' α w‖ ≤ 1 / 2)
    (w313463 : ∀ J', ∀ u ∈ U, ‖w708358 x lam u (α0 J').1 - ∑ α, ψ J' α (t u) * w708358 x lam u α.1‖ ≤
      2 * m * η * T ^ δ')
    (ht : ∀ u ∈ U, t u ∈ ball (0 : ℂ) ρ) (hT : ∀ u ∈ U, 0 ≤ T) (hη : ∀ u ∈ U, 0 ≤ η)
    (hy : ∀ u ∈ U, ∀ β, ‖w708358 x lam u β‖ ≤ T ^ (∑ j, β j)) (D : ℕ) :
    ∀ n' : ℕ, ∀ β ∈ Finset.Nat.antidiagonalTuple 8 D, ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
      (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 ρ)) ∧
      (∀ w ∈ ball (0 : ℂ) ρ, ∑ γ ∈ v035323 (z - 2) δ' D, ‖φ γ w‖ ≤ 1) ∧
      ∀ u ∈ U, ‖w708358 x lam u β - ∑ γ ∈ v035323 (z - 2) δ' D, φ γ (t u) * w708358 x lam u γ‖ ≤
        ((1 / 2 : ℝ) ^ n' + 4 * m * η) * T ^ D := by
  classical
  have w157310 : ∀ u ∈ U, ∀ n : ℕ, 0 ≤ ((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D := fun u hu n =>
    mul_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (hη u hu)))
      (pow_nonneg (hT u hu) _)
  intro n'
  induction n' with
  | zero =>
    intro β hβ
    refine ⟨fun _ _ => 0, fun _ => differentiableOn_const 0, fun w _ => by simp, fun u hu => ?_⟩
    simp only [zero_mul, Finset.sum_const_zero, sub_zero, pow_zero]
    have h1 := hy u hu β
    rw [Finset.Nat.mem_antidiagonalTuple.1 hβ] at h1
    have h2 : 0 ≤ 4 * (m : ℝ) * η * T ^ D :=
      mul_nonneg (mul_nonneg (by positivity) (hη u hu)) (pow_nonneg (hT u hu) _)
    nlinarith
  | succ n ih =>
    intro β hβ
    by_cases w418967 : β ∈ v035323 (z - 2) δ' D
    · refine ⟨fun γ _ => if γ = β then 1 else 0, fun γ => differentiableOn_const _,
        fun w _ => ?_, fun u hu => ?_⟩
      · have h1 : ∀ γ, ‖(if γ = β then (1 : ℂ) else 0)‖ = if γ = β then (1 : ℝ) else 0 := by
          intro γ; split_ifs <;> simp
        rw [Finset.sum_congr rfl (fun γ _ => h1 γ), Finset.sum_ite_eq', if_pos w418967]
      · simp only [ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq', if_pos w418967, sub_self, norm_zero]
        exact w157310 u hu _
    · have hcard : z - 1 ≤ (Finset.univ.filter (fun j => δ' ≤ β j)).card := by
        simp only [v035323, Finset.mem_filter, not_and, not_le] at w418967
        have := w418967 hβ
        omega
      obtain ⟨J, w023720, w489680⟩ := Finset.exists_subset_card_eq hcard
      let J' : w998398 (z - 1) := ⟨J, w489680⟩
      have w214200 : ∀ α : w955148 J δ', ∑ j, α.1 j = δ' := fun α =>
        Finset.Nat.mem_antidiagonalTuple.1 (Finset.mem_filter.1 α.2).1
      have hle : ∀ α : w955148 J δ', ∀ j, α.1 j ≤ β j := by
        intro α j
        by_cases hj : j ∈ J
        · have h1 : α.1 j ≤ ∑ i, α.1 i :=
            Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
          have h2 := (Finset.mem_filter.1 (w023720 hj)).2
          have h3 := w214200 α
          omega
        · rw [(Finset.mem_filter.1 α.2).2 j hj]; exact Nat.zero_le _
      let a0 : Fin 8 → ℕ := (α0 J').1
      let w331914 : Fin 8 → ℕ := fun j => β j - a0 j
      have w168702 : β = w331914 + a0 := funext fun j => by
        have := hle (α0 J') j
        simp only [Pi.add_apply, w331914, a0]
        omega
      have w528902 : ∑ j, w331914 j + δ' = D := by
        rw [← w214200 (α0 J'), ← Finset.sum_add_distrib]
        have h1 : ∀ j, w331914 j + (α0 J').1 j = β j := fun j => by
          have := hle (α0 J') j
          simp only [w331914, a0]
          omega
        rw [Finset.sum_congr rfl (fun j _ => h1 j)]
        exact Finset.Nat.mem_antidiagonalTuple.1 hβ
      have hβ' : ∀ α : w955148 J δ', w331914 + α.1 ∈ Finset.Nat.antidiagonalTuple 8 D := by
        intro α
        rw [Finset.Nat.mem_antidiagonalTuple]
        simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, w214200]
        exact w528902
      have w213212 := fun α : w955148 J δ' => ih (w331914 + α.1) (hβ' α)
      choose Φ w469143 w181837 w282888 using w213212
      refine ⟨fun γ w => ∑ α : w955148 J δ', ψ J' α w * Φ α γ w, ?_, ?_, ?_⟩
      · intro γ
        exact DifferentiableOn.fun_sum fun α _ => (w572745 J' α).mul (w469143 α γ)
      · intro w hw
        calc ∑ γ ∈ v035323 (z - 2) δ' D, ‖∑ α : w955148 J δ', ψ J' α w * Φ α γ w‖
            ≤ ∑ γ ∈ v035323 (z - 2) δ' D, ∑ α : w955148 J δ', ‖ψ J' α w‖ * ‖Φ α γ w‖ :=
              Finset.sum_le_sum fun γ _ => (norm_sum_le _ _).trans
                (le_of_eq (Finset.sum_congr rfl fun α _ => norm_mul _ _))
          _ = ∑ α : w955148 J δ', ‖ψ J' α w‖ * ∑ γ ∈ v035323 (z - 2) δ' D, ‖Φ α γ w‖ := by
              rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
          _ ≤ ∑ α : w955148 J δ', ‖ψ J' α w‖ * 1 :=
              Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (w181837 α w hw) (norm_nonneg _)
          _ ≤ 1 := by simp only [mul_one]; linarith [w022619 J' w hw]
      · intro u hu
        have hq := ht u hu
        have w332219 : w708358 x lam u β = w708358 x lam u w331914 * w708358 x lam u a0 := by
          rw [← w566385, ← w168702]
        have e1 : ∑ γ ∈ v035323 (z - 2) δ' D, (∑ α : w955148 J δ', ψ J' α (t u) * Φ α γ (t u)) *
              w708358 x lam u γ =
            ∑ α : w955148 J δ', ψ J' α (t u) *
              ∑ γ ∈ v035323 (z - 2) δ' D, Φ α γ (t u) * w708358 x lam u γ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => by ring
        have e2 : ∑ α : w955148 J δ', ψ J' α (t u) * (w708358 x lam u (w331914 + α.1) -
              ∑ γ ∈ v035323 (z - 2) δ' D, Φ α γ (t u) * w708358 x lam u γ) =
            w708358 x lam u w331914 * ∑ α : w955148 J δ', ψ J' α (t u) * w708358 x lam u α.1 -
              ∑ α : w955148 J δ', ψ J' α (t u) *
                ∑ γ ∈ v035323 (z - 2) δ' D, Φ α γ (t u) * w708358 x lam u γ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [w566385]
          ring
        have w759487 : w708358 x lam u β - ∑ γ ∈ v035323 (z - 2) δ' D,
              (∑ α : w955148 J δ', ψ J' α (t u) * Φ α γ (t u)) * w708358 x lam u γ =
            w708358 x lam u w331914 * (w708358 x lam u a0 -
                ∑ α : w955148 J δ', ψ J' α (t u) * w708358 x lam u α.1) +
              ∑ α : w955148 J δ', ψ J' α (t u) * (w708358 x lam u (w331914 + α.1) -
                ∑ γ ∈ v035323 (z - 2) δ' D, Φ α γ (t u) * w708358 x lam u γ) := by
          rw [e1, e2, w332219]
          ring
        rw [w759487]
        have hA : ‖w708358 x lam u w331914 * (w708358 x lam u a0 -
            ∑ α : w955148 J δ', ψ J' α (t u) * w708358 x lam u α.1)‖ ≤
            T ^ (∑ j, w331914 j) * (2 * m * η * T ^ δ') := by
          rw [norm_mul]
          exact mul_le_mul (hy u hu w331914) (w313463 J' u hu) (norm_nonneg _) (pow_nonneg (hT u hu) _)
        have hB : ‖∑ α : w955148 J δ', ψ J' α (t u) * (w708358 x lam u (w331914 + α.1) -
            ∑ γ ∈ v035323 (z - 2) δ' D, Φ α γ (t u) * w708358 x lam u γ)‖ ≤
            1 / 2 * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) := by
          calc _ ≤ ∑ α : w955148 J δ', ‖ψ J' α (t u)‖ * ‖w708358 x lam u (w331914 + α.1) -
                ∑ γ ∈ v035323 (z - 2) δ' D, Φ α γ (t u) * w708358 x lam u γ‖ :=
                (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
            _ ≤ ∑ α : w955148 J δ', ‖ψ J' α (t u)‖ * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) :=
                Finset.sum_le_sum fun α _ =>
                  mul_le_mul_of_nonneg_left (w282888 α u hu) (norm_nonneg _)
            _ = (∑ α : w955148 J δ', ‖ψ J' α (t u)‖) * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) := by
                rw [Finset.sum_mul]
            _ ≤ 1 / 2 * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) :=
                mul_le_mul_of_nonneg_right (w022619 J' (t u) hq) (w157310 u hu n)
        have w462571 : T ^ (∑ j, w331914 j) * T ^ δ' = T ^ D := by rw [← pow_add, w528902]
        calc _ ≤ _ := norm_add_le _ _
          _ ≤ T ^ (∑ j, w331914 j) * (2 * m * η * T ^ δ') +
              1 / 2 * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) := add_le_add hA hB
          _ = ((1 / 2 : ℝ) ^ (n + 1) + 4 * m * η) * T ^ D := by
              rw [pow_succ]
              linear_combination (2 * (m : ℝ) * η) * w462571

theorem w887378 (J : Finset (Fin 8)) (w513829 : J.Nonempty) (d : ℕ) : Nonempty (w955148 J d) := by
  obtain ⟨j, hj⟩ := w513829
  refine ⟨⟨Pi.single j d, ?_⟩⟩
  simp only [w118272, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
  refine ⟨by simp, fun i hi => ?_⟩
  have : i ≠ j := fun h => hi (h ▸ hj)
  simp [this]

theorem w243783 (k : ℕ) : Fintype.card (w998398 k) ≤ 256 :=
  (Fintype.card_subtype_le _).trans (by simp [Fintype.card_finset])

theorem w191868 (δ' : ℕ) (α : Fin 8 → ℕ) (hα : ∑ j, α j = δ') :
    (ω δ' α : ℝ) ≤ δ' * ((δ' : ℝ) + 1) ^ 7 := by
  have h : ω δ' α ≤ δ' * (δ' + 1) ^ 7 := by
    unfold ω
    rw [← hα, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
    exact Nat.pow_le_pow_right (by omega) (by have := j.isLt; omega)
  exact_mod_cast h

theorem w851462 (δ' : ℕ) (s : ℝ) (α : Fin 8 → ℕ) :
    Real.exp ((ω δ' α : ℝ) * s) = ∏ j : Fin 8, (Real.exp (s * ((δ' : ℝ) + 1) ^ (j : ℕ))) ^ (α j) := by
  simp_rw [← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  congr 1
  unfold ω
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem w015738 (x : Fin 8 → ℤ) (lam : Fin 8 → ℝ) (w605702 : ∀ j, lam j ≠ 0) (u : ℂ)
    (w351761 : ℂ → Fin 8 → ℤ) (hx : w351761 u = x) (α : Fin 8 → ℕ) :
    w595827 x α = ((∏ j, lam j ^ α j : ℝ) : ℂ) * w708358 w351761 lam u α := by
  unfold w595827 w708358
  rw [hx, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.ofReal_pow, ← mul_pow]
  congr 1
  have : (lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (w605702 j)
  field_simp

end w099071.H.w828672

namespace w099071.H

open Metric Finset

theorem w293355 (w976298 : w731741) : w678560 := by
  classical
  intro δ' m w472162
  set P : ℕ := 256 * m ^ 2 with hP
  set L : ℝ := 8 * ((m : ℝ) + 1) with w842274
  set S : ℝ := 3 * (P : ℝ) * Real.log L with w677583
  set W : ℝ := Real.exp (S * ((δ' : ℝ) * ((δ' : ℝ) + 1) ^ 7)) with w591657
  have hL : 1 < L := by rw [w842274]; have := m.cast_nonneg (α := ℝ); linarith
  have w341834 : 0 < Real.log L := Real.log_pos hL
  have hS0 : 0 ≤ S := by rw [w677583]; positivity
  have w537358 : 1 ≤ W := Real.one_le_exp (by positivity)
  have w083854 : 0 < 1 / (80 * ((m : ℝ) + 1) * W) := by positivity
  refine ⟨Real.exp (S * ((δ' : ℝ) + 1) ^ 7), 1 / (80 * ((m : ℝ) + 1) * W),
    Real.one_le_exp (by positivity), w083854, ?_⟩
  intro z x T U c r η t ch hz3 w714430 hm w254762 hrel w394419 hr
  obtain ⟨w592256, w260191, w437142, w983528, w857322⟩ := w394419
  have w713276 : ∀ J' : w998398 (z - 1), Nonempty (w955148 J'.1 δ') := fun J' =>
    w828672.w887378 J'.1 (by rw [← Finset.card_pos, J'.2]; omega) δ'
  have w214200 : ∀ (J' : w998398 (z - 1)) (α : w955148 J'.1 δ'), ∑ j, α.1 j = δ' := fun J' α =>
    Finset.Nat.mem_antidiagonalTuple.1 (Finset.mem_filter.1 α.2).1
  have hinj : ∀ J' : w998398 (z - 1),
      Function.Injective (fun α : w955148 J'.1 δ' => ((ω δ' α.1 : ℕ) : ℤ)) := by
    intro J' a b hab
    have h1 : ω δ' a.1 = ω δ' b.1 := Nat.cast_injective (R := ℤ) hab
    have hb : ∀ (α : w955148 J'.1 δ') (j : Fin 8), α.1 j ≤ δ' := fun α j => by
      have h2 := w214200 J' α
      have h3 := Finset.single_le_sum (f := fun i => α.1 i) (fun i _ => Nat.zero_le _)
        (Finset.mem_univ j)
      omega
    exact Subtype.ext (w976298 δ' a.1 b.1 (hb a) (hb b) h1)
  have w077374 : ∑ J' : w998398 (z - 1), Fintype.card (w955148 J'.1 δ') ^ 2 ≤ P := by
    calc ∑ J' : w998398 (z - 1), Fintype.card (w955148 J'.1 δ') ^ 2
        ≤ ∑ _J' : w998398 (z - 1), m ^ 2 := Finset.sum_le_sum fun J' _ => Nat.pow_le_pow_left (hm J') 2
      _ = Fintype.card (w998398 (z - 1)) * m ^ 2 := by rw [Finset.sum_const, smul_eq_mul]; rfl
      _ ≤ 256 * m ^ 2 := Nat.mul_le_mul_right _ (w828672.w243783 _)
  obtain ⟨i, w256073, w926297⟩ := w099071.A.w620418 (w998398 (z - 1)) (fun J' => w955148 J'.1 δ')
    (fun J' α => ‖ch J' 0 α‖) (fun J' α => ((ω δ' α.1 : ℕ) : ℤ)) L P 0
    (fun _ _ => norm_nonneg _) hinj hL w077374
  set s : ℝ := 0 + 3 * (i : ℝ) * Real.log L with w039754
  have hs0 : 0 ≤ s := by rw [w039754]; positivity
  have hsS : s ≤ S := by
    rw [w039754, w677583, zero_add]
    have : (i : ℝ) ≤ P := by exact_mod_cast w256073
    gcongr
  obtain ⟨lam, w821520⟩ : ∃ f : Fin 8 → ℝ, f = fun j : Fin 8 => Real.exp (s * ((δ' : ℝ) + 1) ^ (j : ℕ)) :=
    ⟨_, rfl⟩
  have w585435 : ∀ j, 1 ≤ lam j := fun j => by
    rw [w821520]; exact Real.one_le_exp (mul_nonneg hs0 (by positivity))
  refine ⟨lam, fun j => ⟨w585435 j, ?_⟩, ?_⟩
  · rw [w821520]
    refine Real.exp_le_exp.2 (mul_le_mul hsS ?_ (by positivity) hS0)
    exact pow_le_pow_right₀ (by linarith [(δ'.cast_nonneg : (0 : ℝ) ≤ δ')])
      (by have := j.isLt; omega)
  obtain ⟨wt, w713900⟩ : ∃ f : (Fin 8 → ℕ) → ℝ, f = fun α => Real.exp ((ω δ' α : ℝ) * s) :=
    ⟨_, rfl⟩
  have w886841 : ∀ α, 1 ≤ wt α := fun α => by
    rw [w713900]; exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hs0)
  have w828402 : ∀ (J' : w998398 (z - 1)) (α : w955148 J'.1 δ'), wt α.1 ≤ W := by
    intro J' α
    rw [w713900]
    refine Real.exp_le_exp.2 ?_
    rw [mul_comm S]
    exact mul_le_mul (w828672.w191868 δ' α.1 (w214200 J' α)) hsS hs0 (by positivity)
  have hxw : ∀ u (α : Fin 8 → ℕ), w595827 (x u) α = (wt α : ℂ) * w708358 x lam u α := by
    intro u α
    rw [w828672.w015738 (x u) lam (fun j => by linarith [w585435 j]) u x rfl α, w713900]
    simp only
    rw [w828672.w851462 δ' s α, w821520]
  have hg : ∀ J' : w998398 (z - 1), ∃ k : w955148 J'.1 δ', ∀ l, l ≠ k →
      L * ‖ch J' 0 l‖ * Real.exp ((((ω δ' l.1 : ℕ) : ℤ) : ℝ) * s) ≤
        ‖ch J' 0 k‖ * Real.exp ((((ω δ' k.1 : ℕ) : ℤ) : ℝ) * s) := fun J' => w926297 J'
  choose α0 hα0 using hg
  have hst := fun J' : w998398 (z - 1) => w828672.v791119 m (hm J') (ch J') (w260191 J') (w437142 J')
    (w983528 J') (fun α => wt α.1) W (fun α => w886841 α.1) (w828402 J') (α0 J')
    (fun α hα => by
      have h := hα0 J' α hα
      simp only [Int.cast_natCast] at h
      rw [w842274] at h
      rw [w713900]
      exact h)
    _ le_rfl
  choose ψ w572745 w022619 w313463 using hst
  have ht : ∀ u ∈ U, t u ∈ ball (0 : ℂ) (1 / (80 * ((m : ℝ) + 1) * W)) := fun u hu =>
    mem_ball_zero_iff.2 (lt_of_le_of_lt ((w592256 u hu).trans hr) (half_lt_self w083854))
  have hT : ∀ u ∈ U, 0 ≤ T := fun u hu => (abs_nonneg _).trans (w254762 u hu 0)
  have hη : ∀ u ∈ U, 0 ≤ η := by
    intro u hu
    obtain ⟨J, -, w513829⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 8)))
      (n := z - 1) (by simp; omega)
    obtain ⟨l, hl⟩ := w857322 u hu ⟨J, w513829⟩
    exact (norm_nonneg _).trans hl
  have hy : ∀ u ∈ U, ∀ β, ‖w708358 x lam u β‖ ≤ T ^ (∑ j, β j) := by
    intro u hu β
    refine w828672.w389858 _ T (fun j => ?_) β
    rw [norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (by linarith [w585435 j])]
    exact (div_le_self (abs_nonneg _) (w585435 j)).trans (w254762 u hu j)
  have hxb : ∀ u ∈ U, ∀ β, ‖w595827 (x u) β‖ ≤ T ^ (∑ j, β j) := by
    intro u hu β
    refine w828672.w389858 _ T (fun j => ?_) β
    rw [Complex.norm_intCast]
    exact w254762 u hu j
  have w860318 : ∀ (J' : w998398 (z - 1)), ∀ u ∈ U,
      ‖w708358 x lam u (α0 J').1 - ∑ α, ψ J' α (t u) * w708358 x lam u α.1‖ ≤ 2 * m * η * T ^ δ' := by
    intro J' u hu
    have h1 := w313463 J' (t u) (ht u hu) (fun α => w708358 x lam u α.1)
    obtain ⟨l, hl⟩ := w857322 u hu J'
    have w499321 := hrel J' u hu
    have h2 : ∑ α : w955148 J'.1 δ', ch J' (t u) α * (wt α.1 : ℂ) * w708358 x lam u α.1 =
        ∑ α : w955148 J'.1 δ', (ch J' (t u) α - l * c J' u α) * w595827 (x u) α.1 := by
      have h3 : ∑ α : w955148 J'.1 δ', l * c J' u α * w595827 (x u) α.1 = 0 := by
        rw [← mul_zero l, ← w499321, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, h3, sub_zero]
      exact Finset.sum_congr rfl fun α _ => by rw [hxw]; ring
    have h4 : ‖∑ α : w955148 J'.1 δ', (ch J' (t u) α - l * c J' u α) * w595827 (x u) α.1‖ ≤
        m * η * T ^ δ' := by
      calc _ ≤ ∑ α : w955148 J'.1 δ', ‖ch J' (t u) α - l * c J' u α‖ * ‖w595827 (x u) α.1‖ :=
            (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
        _ ≤ ∑ _α : w955148 J'.1 δ', η * T ^ δ' := Finset.sum_le_sum fun α _ => by
            refine mul_le_mul ?_ ?_ (norm_nonneg _) (hη u hu)
            · calc ‖ch J' (t u) α - l * c J' u α‖ = ‖(l • c J' u - ch J' (t u)) α‖ := by
                    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, norm_sub_rev]
                _ ≤ ‖l • c J' u - ch J' (t u)‖ := norm_le_pi_norm _ α
                _ ≤ η := hl
            · have h5 := hxb u hu α.1
              rwa [w214200 J' α] at h5
        _ = Fintype.card (w955148 J'.1 δ') * (η * T ^ δ') := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ ≤ m * (η * T ^ δ') := mul_le_mul_of_nonneg_right (by exact_mod_cast hm J')
            (mul_nonneg (hη u hu) (pow_nonneg (hT u hu) _))
        _ = m * η * T ^ δ' := by ring
    rw [h2] at h1
    linarith
  intro D n' β hβ
  exact w828672.v777704 z δ' m hz3 x lam T η _ U t α0 ψ w572745 w022619 w860318 ht hT hη hy D n' β hβ

end w099071.H
