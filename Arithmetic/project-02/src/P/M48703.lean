import P.M46529

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ : A} {b : Fin k → A}

private def w672996 (g : ℂ → ℝ) : Prop := ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ T, g T ≤ C * (1 + ‖T‖ ^ 2) ^ N

private theorem w672996.add {g g' : ℂ → ℝ} (h : w672996 g) (h' : w672996 g') :
    w672996 fun T => g T + g' T := by
  obtain ⟨C, N, hC, h⟩ := h
  obtain ⟨C', N', hC', h'⟩ := h'
  refine ⟨C + C', N + N', add_nonneg hC hC', fun T => ?_⟩
  have h₁ : (1 : ℝ) ≤ 1 + ‖T‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  rw [add_mul]
  exact add_le_add ((h T).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (Nat.le_add_right _ _)) hC))
    ((h' T).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (Nat.le_add_left _ _)) hC'))

private theorem w672996.v078602 {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℝ} (h : ∀ i, w672996 (g i)) :
    w672996 fun T => ∑ i ∈ s, g i T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, by simp⟩
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

private theorem w715521 (q : ℂ[X]) : w672996 fun T => ‖q.eval T‖ := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C, N, hC, h⟩ := hp.add hq
    exact ⟨C, N, hC, fun T => le_trans (by simpa only [eval_add] using norm_add_le _ _) (h T)⟩
  | monomial n c =>
    refine ⟨‖c‖, n, norm_nonneg c, fun T => ?_⟩
    simp only [eval_monomial, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg T) (by nlinarith [sq_nonneg (‖T‖ - 1)]) n)
      (norm_nonneg c)

theorem v359387.v411055 (hb : v359387 φ b) : IsNoetherianRing A := by
  let _ : Algebra ℂ[X] A := (aeval φ).toRingHom.toAlgebra
  have : Module.Finite ℂ[X] A := ⟨Submodule.fg_def.2 ⟨range b, finite_range b, eq_top_iff.2 fun y _ => by
    obtain ⟨q, rfl, -⟩ := hb y
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ (q a) (Submodule.subset_span ⟨a, rfl⟩)⟩⟩
  exact IsNoetherianRing.of_finite ℂ[X] A

theorem v359387.w127987 (hb : v359387 φ b) (y : A) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ x : A →ₐ[ℂ] ℂ, ‖x y‖ ≤ C * (1 + ‖x φ‖ ^ 2) ^ N := by
  obtain ⟨M, hM⟩ := hb.w227578 fun a => y * b a
  obtain ⟨C, N, hC, h⟩ := w672996.v078602 Finset.univ fun a => w672996.v078602 Finset.univ fun a' =>
    w715521 (M a a')
  refine ⟨C, N, hC, fun x => le_trans ?_ (h (x φ))⟩
  have hx : x ∈ w715738 φ (x φ) := rfl
  set v : Fin k → ℂ := fun a => x (b a)
  have hv₀ : v ≠ 0 := fun h₀ => by
    obtain ⟨q, hq, -⟩ := hb 1
    have h₁ := congrArg x hq
    rw [w851885 hx, map_one,
      Finset.sum_eq_zero fun a _ => by rw [show x (b a) = 0 from congrFun h₀ a, mul_zero]] at h₁
    exact one_ne_zero h₁
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hv₀)
  rw [← norm_smul]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  calc ‖(x y • v) a‖ = ‖∑ a', (M a a').eval (x φ) * v a'‖ := by
        rw [← w851885 hx, ← hM, map_mul]; rfl
    _ ≤ ∑ a', ‖(M a a').eval (x φ)‖ * ‖v‖ := norm_sum_le_of_le _ fun a' _ =>
        (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (norm_le_pi_norm v a') (norm_nonneg _))
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun a => ∑ a', ‖(M a a').eval (x φ)‖)
          (fun _ _ => by positivity) (Finset.mem_univ a)) (norm_nonneg _)

end w439130.w705092.w742786
