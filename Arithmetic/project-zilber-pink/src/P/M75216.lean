import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w296983
open MvPolynomial Complex Metric Filter Topology Function Set
variable {R : ℕ} {g : ℂ → ℂ} {x : ℂ} {r B : ℝ}

theorem w382937 (w575353 : 0 < r) (d : DifferentiableOn ℂ g (closedBall x r)) (h : ∀ t ∈ sphere x r, ‖g t‖ ≤ B) {z} (m : z ∈ closedBall x r) :
    ‖g z‖ ≤ B := by
  rw [← closure_ball x w575353.ne'] at d m
  exact norm_le_of_forall_mem_frontier_norm_le isBounded_ball d.diffContOnCl (by rwa [frontier_ball x w575353.ne']) m
theorem w471058 (w575353 : 0 < r) (s : Multiset ℂ) : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (closedBall x r) →
    (∀ t ∈ sphere x r, ‖(s.map (t - ·)).prod * g t‖ ≤ B) → r ^ s.card * ‖g x‖ ≤ B := by
  refine s.induction_on (fun g d h => by simpa using w382937 w575353 d (by simpa using h) (mem_closedBall_self w575353.le)) fun β s ih g d h => ?_
  have := ih (fun t => (r - starRingEnd ℂ (β - x) * (t - x) / r) * g t) (.mul (by fun_prop) d) fun t m => (le_of_eq ?_).trans (h t m)
  · simpa [pow_succ, mul_assoc, abs_of_pos w575353] using this
  rw [mem_sphere_iff_norm] at m
  have e : r - starRingEnd ℂ (β - x) * (t - x) / r = (t - x) / r * starRingEnd ℂ (t - β) := by
    have := mul_conj' (t - x)
    have n := ofReal_ne_zero.2 w575353.ne'
    simp only [m, map_sub] at this ⊢
    field_simp
    linear_combination -this
  simp only [e, Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_div, m, norm_real, Real.norm_of_nonneg w575353.le, div_self w575353.ne', norm_conj]
  ring
theorem w632657 {p : Polynomial ℂ} {n : ℕ} (l : p.natDegree ≤ n) (l' : n ≤ R) (m : x ≠ 0 ∧ ‖x‖ < 900)
    (d : DifferentiableOn ℂ g {t | t ≠ 0 ∧ ‖t‖ < 1000}) (h : ∀ t, t ≠ 0 ∧ ‖t‖ < 1000 → ‖p.eval t * g t‖ ≤ B) :
    ‖p.coeff n * (x ^ R * g x)‖ ≤ 1000 ^ R * B := by
  have b := (norm_nonneg _).trans (h x ⟨m.1, by linarith [m.2]⟩)
  obtain l | rfl := l.lt_or_eq
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt l, b]
  have x0 := norm_pos_iff.2 m.1
  have s : closedBall x (‖x‖ / 10) ⊆ {t | t ≠ 0 ∧ ‖t‖ < 1000} := fun t i => by
    have := abs_le.1 ((abs_norm_sub_norm_le t x).trans (mem_closedBall_iff_norm.1 i))
    exact ⟨norm_pos_iff.1 (by linarith [this.1]), by linarith [this.2, m.2]⟩
  have := w471058 (by positivity) p.roots _ ((d.mono s).const_mul p.leadingCoeff) fun t i =>
    (le_of_eq (by rw [(IsAlgClosed.splits p).eval_eq_prod_roots, mul_left_comm, mul_assoc])).trans (h t (s (sphere_subset_closedBall i)))
  obtain ⟨k, rfl⟩ := exists_add_of_le l'
  rw [IsAlgClosed.card_roots_eq_natDegree] at this
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))
  rw [mul_left_comm, norm_mul, norm_pow, ← mul_assoc, pow_add, pow_add, mul_right_comm (1000 ^ _), ← mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  gcongr <;> linarith [m.2]
theorem w744003 {S : Finset ℕ} {c : ℕ → ℂ} {n : ℕ → ℤ} {k} (m : k ∈ S) (h : ∀ i ∈ S.erase k, n i < n k) (e : ∑ i ∈ S, c i * x ^ n i = 0)
    (b : ∀ i, ‖c i‖ ≤ B) : ‖c k * x‖ ≤ S.card * B := by
  have w277002 := (norm_nonneg _).trans (b k)
  rw [norm_mul]
  obtain l | l := le_total ‖x‖ 1
  · exact (mul_le_of_le_one_right (norm_nonneg _) l).trans ((b k).trans (le_mul_of_one_le_left w277002 (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨k, m⟩))))
  have x0 := one_pos.trans_le l
  rw [← Finset.add_sum_erase _ _ m, add_eq_zero_iff_eq_neg] at e
  refine le_of_mul_le_mul_right ?_ (zpow_pos x0 (n k - 1))
  rw [mul_assoc, mul_comm ‖x‖, ← zpow_add_one₀ x0.ne', sub_add_cancel, ← norm_zpow, ← norm_mul, e, norm_neg, mul_assoc, ← nsmul_eq_mul]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i m => ?_)).trans
    (nsmul_le_nsmul_left (by positivity) Finset.card_erase_le)
  rw [norm_mul, norm_zpow]
  exact mul_le_mul (b i) (zpow_le_zpow_right₀ l (Int.le_sub_one_of_lt (h i m))) (by positivity) w277002

theorem v706487 {s : Set ℂ} (m : s ∈ 𝓝 0) (d : DifferentiableOn ℂ g (s \ {0})) (h : ∀ t ∈ s \ {0}, ‖g t‖ ≤ B) :
    ∃ G, DifferentiableOn ℂ G s ∧ ∀ t ≠ 0, G t = g t :=
  ⟨_, differentiableOn_update_limUnder_of_bddAbove m d ⟨B, forall_mem_image.2 h⟩, fun _ n => update_of_ne n _ _⟩
theorem w988750 (d : DifferentiableOn ℂ g (ball 0 3 \ {0})) (h : ∀ t ∈ ball 0 3 \ {0}, ‖g t‖ ≤ B) {z} (m : x ≠ 0 ∧ ‖x‖ < 2) (m' : z ≠ 0 ∧ ‖z‖ < 2) :
    ‖g x - g z‖ ≤ B * ‖x - z‖ := by
  obtain ⟨G, d, e⟩ := v706487 (ball_mem_nhds 0 three_pos) d h
  have s : ∀ t ∈ ball (0 : ℂ) 2, closedBall t 1 ⊆ ball 0 3 := fun t i => closedBall_subset_ball' (by linarith [mem_ball.1 i])
  have b : ∀ t ∈ ball 0 3, t ≠ 0 → ‖G t‖ ≤ B := fun t i n => e t n ▸ h t ⟨i, n⟩
  have s0 := s 0 (mem_ball_self two_pos)
  have w277002 := w382937 one_pos (d.mono s0) (fun t i => b t (s0 (sphere_subset_closedBall i)) (ne_of_mem_sphere i one_ne_zero))
    (mem_closedBall_self zero_le_one)
  rw [← e x m.1, ← e z m'.1]
  exact (convex_ball 0 2).norm_image_sub_le_of_norm_deriv_le (fun t i => d.differentiableAt (isOpen_ball.mem_nhds
    (s t i (mem_closedBall_self zero_le_one)))) (fun t i => (norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
      (d.diffContOnCl_ball (s t i)) fun u k => if n : u = 0 then n ▸ w277002 else b u (s t i (sphere_subset_closedBall k)) n).trans_eq (div_one B))
    (mem_ball_zero_iff.2 m'.2) (mem_ball_zero_iff.2 m.2)

abbrev D : Set ℂ := closedBall 0 850 \ {0}
def w488775 (g : ℂ → ℂ) : Prop := ∃ M, ∀ t ∈ D, ‖g t‖ ≤ M
theorem w488775.v376620 {g' : ℂ → ℂ} (h : w488775 g) (c : ℂ) (e : ∀ t ∈ D, g' t = c * g t) : w488775 g' :=
  let ⟨M, h⟩ := h; ⟨‖c‖ * M, fun t m => by rw [e t m, norm_mul]; exact mul_le_mul_of_nonneg_left (h t m) (norm_nonneg _)⟩
theorem w236842 (h : ContinuousOn g (closedBall 0 850)) : w488775 g := ((isCompact_closedBall 0 850).exists_bound_of_continuousOn h).imp fun _ h t m => h t m.1
theorem w902915 : closedBall (0 : ℂ) 850 ∈ 𝓝 0 := closedBall_mem_nhds 0 (by norm_num)
theorem w582664 : closedBall (0 : ℂ) 850 ⊆ ball 0 900 := closedBall_subset_ball (by norm_num)
theorem w457948 (m : x ∈ D) : x ≠ 0 ∧ ‖x‖ < 900 := ⟨m.2, mem_ball_zero_iff.1 (w582664 m.1)⟩
theorem w488775.w382937 (h : w488775 g) (d : DifferentiableOn ℂ g D) (b : ∀ t ∈ D, ‖t‖ = 850 → ‖g t‖ ≤ B) (m : x ∈ D) : ‖g x‖ ≤ B := by
  obtain ⟨M, h⟩ := h
  obtain ⟨G, d, e⟩ := v706487 w902915 d h
  exact e x m.2 ▸ w296983.w382937 (by norm_num) d (fun t i => have n := ne_of_mem_sphere i (by norm_num)
    (e t n).symm ▸ b t ⟨sphere_subset_closedBall i, n⟩ (mem_sphere_zero_iff_norm.1 i)) m.1
theorem w833574 (k : ℤ) : DifferentiableOn ℂ (· ^ k) D := differentiableOn_zpow k _ (.inl fun h => h.2 rfl)
theorem v121985 (d : DifferentiableOn ℂ g D) (z : ∀ t ∈ D, g t ≠ 0) (n : ℕ) : ∀ k : ℤ, (w488775 fun t => g t * t ^ (-k)) →
    (w488775 fun t => (g t)⁻¹ * t ^ (k + n)) → ∃ l ∈ Icc k (k + n), (w488775 fun t => g t * t ^ (-l)) ∧ w488775 fun t => (g t)⁻¹ * t ^ (- -l) := by
  induction n with
  | zero => exact fun k h h' => ⟨k, by simp, h, by simpa using h'⟩
  | succ n ih =>
    intro k ⟨M, h⟩ h'
    obtain ⟨G, d', e⟩ := v706487 w902915 (d.mul (w833574 (-k))) h
    by_cases c : G 0 = 0
    · obtain ⟨l, m, h⟩ := ih (k + 1) ((w236842 ((continuousOn_dslope w902915).2 ⟨d'.continuousOn, d'.differentiableAt w902915⟩)).v376620 1 fun t m => by
        rw [dslope_of_ne _ m.2, slope_def_field, c, e t m.2, neg_add, zpow_add₀ m.2]; simp [div_eq_mul_inv, mul_assoc])
        (by rwa [add_assoc, add_comm 1, ← Nat.cast_succ])
      exact ⟨l, ⟨by linarith [m.1], by push_cast; linarith [m.2]⟩, h⟩
    · exact ⟨k, ⟨le_rfl, by omega⟩, ⟨M, h⟩, (w236842 (d'.continuousOn.inv₀ fun t m => if n : t = 0 then n ▸ c else
        e t n ▸ mul_ne_zero (z t ⟨m, n⟩) (zpow_ne_zero _ n))).v376620 1 fun t m => by simp [e t m.2, mul_comm]⟩
theorem w424345 (z : ∀ t ∈ D, g t ≠ 0) {k l : ℤ} (h : w488775 fun t => g t * t ^ (-l)) (h' : w488775 fun t => (g t)⁻¹ * t ^ (- -k)) : l ≤ k := by
  obtain ⟨M, h⟩ := h
  obtain ⟨M', h'⟩ := h'
  by_contra! c
  obtain ⟨n, rfl⟩ := Int.le.dest (Int.add_one_le_of_lt c)
  obtain ⟨t, m, b⟩ := ((((show Continuous fun t : ℂ => M * M' * ‖t ^ (n + 1)‖ by fun_prop).tendsto 0).eventually_lt_const (u := 1)
    (by simp)).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ)) |>.and (inter_mem (mem_nhdsWithin_of_mem_nhds w902915) self_mem_nhdsWithin)).exists
  refine m.not_ge (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul (h t b) (h' t b) (norm_nonneg _)
    ((norm_nonneg _).trans (h t b))) (norm_nonneg _)))
  rw [← norm_mul, ← norm_mul, mul_mul_mul_comm, mul_inv_cancel₀ (z t b), one_mul, ← zpow_natCast, ← zpow_add₀ b.2, ← zpow_add₀ b.2,
    show -(k + 1 + n) + - -k + (n + 1 : ℕ) = 0 by omega, zpow_zero, norm_one]
end w399838.v999912.w296983
