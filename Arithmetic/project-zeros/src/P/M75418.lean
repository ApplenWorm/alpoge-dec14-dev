module

public import P.M86723

@[expose] public section

noncomputable section

open scoped BigOperators

namespace w920300.w983446

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem w584253 (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) {l L : ℝ} (w717807 : l ≤ L)
    (f g : G → ℝ → ℝ) (hf : ∀ τ u, u < L → f τ u = 0) (hg : ∀ τ u, l ≤ u → g τ u = 0) :
    w438198 sh K₀ Z U f g = 0 := by
  unfold w438198
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j _ => ?_
  have w463900 : 0 ≤ (j : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  have w579418 : ∀ c : G, ∀ τ : G,
      ∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u) = 0 := by
    intro c τ
    have h : (fun u => f τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)) = fun _ => 0 := by
      funext u
      by_cases hu : l ≤ u
      · rw [hg _ _ hu]; ring
      · rw [hf _ _ (by linarith [not_le.1 hu])]; ring
    rw [h, intervalIntegral.integral_zero]
  simp [w579418]

theorem w252067 (sh : G → ℕ → ℝ) (w800729 : ∀ c p, 0 ≤ sh c p) (K₀ : ℕ) (Z U : ℝ) (hU : 0 ≤ U)
    (f : G → ℝ → ℝ) (hf : ∀ τ u, 0 ≤ f τ u) : 0 ≤ w438198 sh K₀ Z U f f := by
  unfold w438198
  refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun j _ => ?_
  refine mul_nonneg (Real.log_natCast_nonneg p) (Finset.sum_nonneg fun c _ =>
    mul_nonneg (w800729 c p) (Finset.sum_nonneg fun τ _ => ?_))
  exact intervalIntegral.integral_nonneg hU fun u _ =>
    mul_nonneg (mul_nonneg (hf _ _) (hf _ _)) (Real.exp_pos _).le

end w920300.w983446
