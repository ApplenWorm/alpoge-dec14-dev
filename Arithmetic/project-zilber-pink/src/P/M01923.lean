import P.M76023

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w209888.w417231
open MvPolynomial Metric Filter Topology
section
variable {R σ τ : Type} [Field R]
theorem w319424 (g : σ → MvPolynomial τ R) (h : ∀ i, (g i).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (aeval g P).totalDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (h i)).trans_eq (mul_one _))).trans (le_totalDegree hd))
variable [Fintype τ] (b : σ → R) (A : τ → σ → R)
def w255389 (P : MvPolynomial σ R) : MvPolynomial τ R := aeval (fun i => C (b i) + ∑ l, C (A l i) * X l) P
theorem w344394 (P : MvPolynomial σ R) : (w255389 b A P).totalDegree ≤ P.totalDegree := w319424 _ (fun i =>
  (totalDegree_add _ _).trans (max_le ((totalDegree_C _).trans_le zero_le_one) (totalDegree_finsetSum_le fun l _ =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])))) P
theorem w946604 (P : MvPolynomial σ R) (w : τ → R) : eval w (w255389 b A P) = eval (b + ∑ l, w l • A l) P :=
  (aeval_bind₁ w _ P).trans (congrArg (aeval · P) (_root_.funext fun i => by simp [mul_comm, Finset.sum_apply]))
theorem w746703 [CharZero R] {P : MvPolynomial σ R} {κ : ℕ} (h : P.totalDegree ≤ κ)
    (z : ∀ ν : τ → ℕ, (∀ l, ν l ≤ κ) → eval (b + ∑ l, (ν l : R) • A l) P = 0) (w : τ → R) : eval (b + ∑ l, w l • A l) P = 0 := by
  classical
  have := eq_zero_of_eval_zero_at_prod_finset (w255389 b A P) (fun _ => (Finset.range (κ + 1)).image (Nat.cast : ℕ → R)) (fun l => by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans ((w344394 b A P).trans h))) fun x hx => by
      choose ν h1 h2 using fun l => Finset.mem_image.1 (hx l)
      obtain rfl : (fun l => (ν l : R)) = x := _root_.funext h2
      rw [w946604]
      exact z ν fun l => Nat.lt_succ_iff.1 (Finset.mem_range.1 (h1 l))
  rw [← w946604, this, map_zero]
end

theorem w240538 (p : Polynomial ℝ) : ∃ c : ℕ, ∀ x : ℝ, 2 ≤ x → p.eval x ≤ x ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x h => ?_⟩
    have h1 := (ha x h).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right a b))
    have h2 := (hb x h).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left b a))
    have h3 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ x ^ (a + b))
    rw [Polynomial.eval_add, pow_succ]
    linarith
  | monomial k a =>
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt a (one_lt_two : (1 : ℝ) < 2)
    refine ⟨n + k, fun x h => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact mul_le_mul_of_nonneg_right (hn.le.trans (pow_le_pow_left₀ zero_le_two h n)) (by positivity)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {Ψ : E → F} {c z : E} {δ B : ℝ}
  (δ0 : 0 < δ) (d : DifferentiableOn ℂ Ψ (ball c δ)) (b : ∀ z ∈ ball c δ, ‖Ψ z‖ ≤ B)
include δ0 b
theorem v357690 : Set.MapsTo Ψ (ball c δ) (closedBall (Ψ c) (2 * B)) := fun z hz =>
  mem_closedBall_iff_norm.2 ((norm_sub_le _ _).trans (by linarith [b z hz, b c (mem_ball_self δ0)]))
include d
theorem w103319 : ‖fderiv ℂ Ψ c‖ ≤ 2 * B / δ := Complex.norm_fderiv_le_div_of_mapsTo_ball d (v357690 δ0 b) δ0
theorem w488675 (hz : z ∈ ball c δ) : ‖Ψ z - Ψ c‖ ≤ 2 * B / δ * ‖z - c‖ := by
  simpa only [dist_eq_norm] using Complex.dist_le_div_mul_dist_of_mapsTo_ball d (v357690 δ0 b) hz
theorem w426347 (hz : z ∈ ball c δ) : ‖Ψ z - Ψ c - fderiv ℂ Ψ c (z - c)‖ ≤ 4 * B * (‖z - c‖ / δ) ^ 2 := by
  have e : ∀ w, Ψ w - fderiv ℂ Ψ c (w - c) - (Ψ c - fderiv ℂ Ψ c (c - c)) = Ψ w - Ψ c - fderiv ℂ Ψ c (w - c) := fun w => by
    rw [sub_self, map_zero, sub_zero, sub_right_comm]
  have := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := fun w => Ψ w - fderiv ℂ Ψ c (w - c)) (n := 1) (R₂ := 4 * B)
    (d.sub ((fderiv ℂ Ψ c).differentiable.comp (differentiable_id.sub_const c)).differentiableOn) (fun w hw => by
      rw [mem_closedBall_iff_norm, e]
      have a1 := mem_closedBall_iff_norm.1 (v357690 δ0 b hw)
      have a2 := ((fderiv ℂ Ψ c).le_opNorm_of_le (mem_ball_iff_norm.1 hw).le).trans (mul_le_mul_of_nonneg_right (w103319 δ0 d b) δ0.le)
      rw [div_mul_cancel₀ _ δ0.ne'] at a2
      exact (norm_sub_le _ _).trans (by linarith)) (by
      simp only [e, pow_one]
      exact (d.differentiableAt (ball_mem_nhds c δ0)).hasFDerivAt.isLittleO.norm_right) hz
  rwa [dist_eq_norm, e, dist_eq_norm] at this
end

end w581521.w209888.w417231
