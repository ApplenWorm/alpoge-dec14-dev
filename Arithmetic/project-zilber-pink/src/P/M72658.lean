import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.w276988.w241030
open Metric Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : E → ℂ} {Ω : Set E} {a u w z : E} {r ρ M θ : ℝ}
theorem w525304 (d : DifferentiableOn ℂ G (closedBall a (4 * r))) (b : ∀ v ∈ closedBall a (4 * r), ‖G v‖ ≤ M) (t : 0 ≤ θ)
    (s : ∀ v ∈ closedBall a r, ‖G v‖ ≤ M * θ ^ 2) (m : z ∈ closedBall a (2 * r)) : ‖G z‖ ≤ M * θ := by
  have k : ∀ {ζ : ℂ} {c q : ℝ}, ‖ζ‖ ≤ c → c * (2 * r) = q → a + ζ • (z - a) ∈ closedBall a q := fun h e => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, ← e]
    exact mul_le_mul h (mem_closedBall_iff_norm.1 m) (norm_nonneg _) ((norm_nonneg _).trans h)
  have i : ∀ {ζ : ℂ} {c : ℝ}, 0 < c → c ≤ ‖ζ‖ → ‖ζ⁻¹‖ ≤ c⁻¹ := fun p h => (norm_inv _).trans_le (inv_anti₀ p h)
  have o : (2⁻¹ : ℝ) < 2 := by norm_num
  have o' : (0 : ℝ) < 2⁻¹ := by norm_num
  have M0 := (norm_nonneg _).trans (b _ (k (ζ := 0) (c := 2) (by simp) (by ring)))
  have e : DifferentiableOn ℂ (fun ζ : ℂ => G (a + ζ • (z - a)) * G (a + ζ⁻¹ • (z - a))) (norm ⁻¹' Icc 2⁻¹ 2) :=
    (d.comp (f := fun ζ : ℂ => a + ζ • (z - a)) (by fun_prop) fun ζ h => k h.2 (by ring)).mul
      (d.comp (f := fun ζ : ℂ => a + ζ⁻¹ • (z - a)) (((differentiableOn_id.inv fun ζ h => norm_pos_iff.1 (o'.trans_le h.1)).smul_const _).const_add _)
        fun ζ h => k (i o' h.1) (by ring))
  have := Complex.norm_le_of_forall_mem_frontier_norm_le (U := norm ⁻¹' Ioo 2⁻¹ 2) (C := (M * θ) ^ 2)
    (isBounded_ball.subset fun ζ h => mem_ball_zero_iff.2 h.2)
    (e.mono ((continuous_norm.closure_preimage_subset _).trans_eq (by rw [closure_Ioo o.ne]))).diffContOnCl (fun ζ h => by
      have h := continuous_norm.frontier_preimage_subset _ h
      rw [frontier_Ioo o] at h
      rcases h with h | h
      · exact (norm_mul_le_of_le (s _ (k h.le (by ring))) (b _ (k (i o' h.ge) (by ring)))).trans_eq (by ring)
      · exact (norm_mul_le_of_le (b _ (k h.le (by ring))) (s _ (k (i two_pos h.ge) (by ring)))).trans_eq (by ring))
    (z := 1) (subset_closure ⟨by norm_num, by norm_num⟩)
  rw [inv_one, one_smul, add_sub_cancel, norm_mul, ← sq] at this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg M0 t) two_ne_zero).1 this
theorem v537254 [NormedSpace ℝ E] (w321856 : Convex ℝ Ω) (d : DifferentiableOn ℂ G Ω) (b : ∀ v, ball v ρ ⊆ Ω → ‖G v‖ ≤ M) (hu : ball u (2 * ρ) ⊆ Ω)
    (hw : ball w (2 * ρ) ⊆ Ω) {n : ℕ} (n0 : 0 < n) (l : ‖w - u‖ ≤ n * r) (w575353 : 0 < r) (q : 4 * r ≤ ρ) (t : 0 ≤ θ) (t' : θ ≤ 1)
    (s : ∀ v ∈ closedBall u r, ∃ v' ∈ closedBall v (r * θ ^ 2 ^ n / 4), ‖G v'‖ ≤ M * θ ^ 2 ^ n / 2) : ‖G w‖ ≤ M * θ := by
  have n1 : (0 : ℝ) < n := Nat.cast_pos.2 n0
  have p : 0 < ρ := by linarith
  have k : ∀ j : ℕ, j ≤ n → ∀ v ∈ closedBall (u + (j / n : ℝ) • (w - u)) (4 * r), ball v ρ ⊆ Ω := fun j h v m =>
    (ball_subset_ball' (ε₂ := 2 * ρ) (y := u + (j / n : ℝ) • (w - u)) (by linarith [mem_closedBall.1 m])).trans fun x y => by
      rw [mem_ball_iff_norm] at y
      have := w321856.add_smul_sub_mem (hu (add_mem_ball_iff_norm.2 y)) (hw (add_mem_ball_iff_norm.2 y))
        ⟨div_nonneg j.cast_nonneg n1.le, div_le_one_of_le₀ (Nat.cast_le.2 h) n1.le⟩
      rwa [add_sub_add_right_eq_sub, add_right_comm, add_sub_cancel] at this
  have c : ∀ j ≤ n, ∀ θ : ℝ, 0 ≤ θ → (∀ v ∈ closedBall u r, ‖G v‖ ≤ M * θ ^ 2 ^ j) →
      ∀ v ∈ closedBall (u + (j / n : ℝ) • (w - u)) r, ‖G v‖ ≤ M * θ := fun j => by
    induction j with
    | zero => exact fun _ θ _ s => by simpa using s
    | succ j ih =>
      intro h θ t s v m
      have h' := Nat.le_of_succ_le h
      refine w525304 (d.mono fun v m => k j h' v m (mem_ball_self p)) (fun v m => b v (k j h' v m)) t
        (ih h' _ (sq_nonneg θ) fun v m => by rw [← pow_mul, ← pow_succ']; exact s v m) (closedBall_subset_closedBall' ?_ m)
      rw [dist_add_left, dist_eq_norm, ← sub_smul, ← sub_div, Nat.cast_succ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        one_div_mul_eq_div]
      linarith [(div_le_iff₀' n1).2 l]
  refine c n le_rfl θ t (fun v m => ?_) w (by simp [n1.ne', w575353.le])
  obtain ⟨v', m', s⟩ := s v m
  have k' : ∀ x ∈ ball v r, ball x ρ ⊆ Ω := fun x y => k 0 n0.le x (by
    rw [Nat.cast_zero, zero_div, zero_smul, add_zero]
    exact closedBall_subset_closedBall' (by linarith [mem_closedBall.1 m]) (ball_subset_closedBall y))
  have M0 := (norm_nonneg _).trans (b v (k' v (mem_ball_self w575353)))
  have := (Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := M + M) (d.mono fun x y => k' x y (mem_ball_self p))
    (fun x y => mem_closedBall_iff_norm.2 (norm_sub_le_of_le (b x (k' x y)) (b v (k' v (mem_ball_self w575353)))))
    (closedBall_subset_ball (by nlinarith [pow_le_one₀ (n := 2 ^ n) t t']) m')).trans
      (mul_le_mul_of_nonneg_left m' (by positivity))
  rw [dist_eq_norm', show (M + M) / r * (r * θ ^ 2 ^ n / 4) = M * θ ^ 2 ^ n / 2 by field_simp; ring] at this
  linarith [norm_sub_norm_le (G v) (G v')]
end w399838.w276988.w241030
