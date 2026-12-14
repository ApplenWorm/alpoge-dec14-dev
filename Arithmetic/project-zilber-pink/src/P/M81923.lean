import Mathlib
import P.M38989
import P.M54433
import P.M28201
import P.M24904

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.A.w652463

open Complex Metric

theorem w319929 {N : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ (K : ℕ) (K0 : ℝ), 1 ≤ K0 ∧ ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, w099071.w046811 l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖w099071.w046811 l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), w099071.w046811 k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1) := by
  obtain ⟨w310890, w269957, hA⟩ := w099071.A.w663006 N g (ball 0 1) {0} (1 / 2) isOpen_ball
    (isConnected_ball one_pos) hg isCompact_singleton (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact ball_subset_ball (by norm_num))
  refine ⟨w310890, max w269957 1, le_max_right _ _, fun c => ⟨?_, ?_⟩⟩
  · intro h0 q hq
    by_contra w713276
    obtain ⟨-, -, l, hl, w789970, -⟩ := hA c ⟨q, hq, w713276⟩ 0 rfl
    exact w789970 (h0 l hl)
  · intro M hM w639332 q hq
    set φ : ℂ → ℂ := fun q => ∑ j, c j * g j q with hφ
    have hdiff : DifferentiableOn ℂ φ (ball 0 1) := w099071.A.w222866.w169699 g _ hg c
    have hK1 : 0 ≤ max w269957 1 := le_trans zero_le_one (le_max_right _ _)
    have w700477 : ∀ t ∈ closedBall (0 : ℂ) (1 / 2), ‖φ t‖ ≤ max w269957 1 * M := by
      intro t ht
      have w802162 : t ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) ht
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, φ u ≠ 0
      · obtain ⟨-, -, l, hl, -, hsup⟩ := hA c hz 0 rfl
        have h1 : (1 / 2 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : 0 ≤ (1 / 2 : ℝ) ^ l := by positivity
        calc ‖φ t‖ ≤ w269957 * ‖w099071.w046811 l φ 0‖ * (1 / 2) ^ l := hsup t ht
          _ ≤ max w269957 1 * M * 1 :=
            mul_le_mul (mul_le_mul (le_max_left _ _) (w639332 l hl) (norm_nonneg _) hK1) h1 h2
              (mul_nonneg hK1 hM)
          _ = max w269957 1 * M := mul_one _
      · push_neg at hz
        rw [hz t w802162, norm_zero]
        exact mul_nonneg hK1 hM
    have hdc : DiffContOnCl ℂ φ (ball 0 (1 / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num)]
      exact hdiff.mono (closedBall_subset_ball (by norm_num))
    have h := w099071.A.w531384 φ 0 (1 / 2) (max w269957 1 * M) (by norm_num) hdc w700477 (w310890 + 1) q
      (by rw [sub_zero]; linarith)
    have e : ‖q - 0‖ / (1 / 2 : ℝ) = 2 * ‖q‖ := by rw [sub_zero]; ring
    simp only [sub_zero] at h
    rw [← e, sub_zero]
    exact h

end w099071.A.w652463

namespace w099071.A

open Complex Metric w099071.A.w652463

theorem w215183 : w099071.A.w510915 := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := w319929 g hg
  refine ⟨K, (δ + 1) * (2 * K0 * 2 ^ (K + 1)), by positivity, fun w => ⟨?_, ?_⟩⟩
  · intro u hu
    set M := ‖w875187 K g w‖ with hM
    have hhead : v118388 K g w u = ∑ i : Fin (δ + 1),
        u ^ (i : ℕ) * ∑ k ∈ Finset.range (K + 1), w046811 k (w737268 g w i) 0 * w221971 u ^ k := by
      simp only [v118388, w833456, w875187, w022354]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => w046811 k (w737268 g w i) 0 * w221971 u ^ k), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have w430188 : w806145 g w u - v118388 K g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) *
        (w737268 g w i (w221971 u) - ∑ k ∈ Finset.range (K + 1), w046811 k (w737268 g w i) 0 * w221971 u ^ k) := by
      rw [w024792, hhead, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hi : ∀ i : Fin (δ + 1), ‖u ^ (i : ℕ) *
        (w737268 g w i (w221971 u) - ∑ k ∈ Finset.range (K + 1), w046811 k (w737268 g w i) 0 * w221971 u ^ k)‖ ≤
        2 * K0 * 2 ^ (K + 1) * M * ‖w221971 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
      intro i
      have hc : ∀ l ≤ K, ‖w046811 l (fun q => ∑ j, w i j * g j q) 0‖ ≤ M := by
        intro l hl
        have h1 : ‖w875187 K g w ⟨l, by omega⟩ i‖ ≤ ‖w875187 K g w ⟨l, by omega⟩‖ := norm_le_pi_norm _ i
        have h2 : ‖w875187 K g w ⟨l, by omega⟩‖ ≤ M := norm_le_pi_norm _ _
        exact le_trans h1 h2
      have hr := (hS (w i)).2 M (norm_nonneg _) hc (w221971 u) hu
      have hu1 : ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ δ := by
        calc ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ (i : ℕ) := by gcongr; linarith
          _ ≤ (1 + ‖u‖) ^ δ := pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by omega)
      rw [norm_mul, norm_pow]
      calc ‖u‖ ^ (i : ℕ) * ‖w737268 g w i (w221971 u) -
            ∑ k ∈ Finset.range (K + 1), w046811 k (w737268 g w i) 0 * w221971 u ^ k‖
          ≤ (1 + ‖u‖) ^ δ * (2 * (K0 * M) * (2 * ‖w221971 u‖) ^ (K + 1)) :=
            mul_le_mul hu1 hr (norm_nonneg _) (by positivity)
        _ = 2 * K0 * 2 ^ (K + 1) * M * ‖w221971 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by ring
    rw [w430188]
    calc ‖∑ i : Fin (δ + 1), u ^ (i : ℕ) *
          (w737268 g w i (w221971 u) - ∑ k ∈ Finset.range (K + 1), w046811 k (w737268 g w i) 0 * w221971 u ^ k)‖
        ≤ ∑ i : Fin (δ + 1), 2 * K0 * 2 ^ (K + 1) * M * ‖w221971 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => hi i))
      _ = (δ + 1) * (2 * K0 * 2 ^ (K + 1)) * M * ‖w221971 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  · rintro ⟨u, hu, hfu⟩ he
    apply hfu
    rw [w024792]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have h0 : ∀ l ≤ K, w046811 l (fun q => ∑ j, w i j * g j q) 0 = 0 := by
      intro l hl
      exact congrFun (congrFun he ⟨l, by omega⟩) i
    have := (hS (w i)).1 h0 (w221971 u) (w657218 hu)
    simp only [w737268]
    rw [this, mul_zero]

end w099071.A
