import P.M42699

open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

namespace w341306.w776185

theorem w323815.low {E : Type} [NormedAddCommGroup E] (x y : E) {b : ℝ} (h : ‖y‖ ≤ b) : ‖x‖ ^ 2 - 2 * ‖x‖ * b ≤ ‖x + y‖ ^ 2 := by
  have a := abs_norm_sub_norm_le x (-y)
  rw [norm_neg, sub_neg_eq_add] at a
  have c := (sq_abs _).ge.trans (pow_le_pow_left₀ (abs_nonneg _) a 2)
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg x), sq_nonneg ‖y‖]

theorem w323815.v585129 {n : ℕ} (F : w704041 n) : 0 ≤ size F := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem w323815.w236842 (sl : w064238) {n : ℕ} (d : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : w704041 n →ₗ[ℂ] E) :
    ∃ c ≥ (0 : ℝ), ∀ ξ : w704041 n, ξ.IsHomogeneous d → ‖f ξ‖ ≤ c * size ξ := by
  obtain ⟨s, -, h⟩ := (sl n d).2.1
  refine ⟨∑ α ∈ s, ‖f (monomial α 1)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ m => ?_⟩
  rw [congrArg f (h ξ m).1, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((sl n d).1 ξ ξ 1 α).1 (norm_nonneg _)

theorem w323815.w067924 (w161593 : w211864) {r : ℕ} (T R N : Matrix (Fin r) (Fin r) ℂ) (s : ℂ) {b : ℝ} (n : ‖v821038 N‖ = 1) (h : ‖v821038 R‖ ≤ b * ‖s‖ ^ 2) :
    ‖v821038 (Tᴴ * N - N * Tᴴ)‖ ^ 2 * ‖s‖ ^ 2 - 4 * b * ‖v821038 (Tᴴ * N - N * Tᴴ)‖ * ‖s‖ ^ 3 ≤ ‖v821038 ((s • T + R)ᴴ * N - N * (s • T + R)ᴴ)‖ ^ 2 := by
  have e : (s • T + R)ᴴ * N - N * (s • T + R)ᴴ = star s • (Tᴴ * N - N * Tᴴ) + (Rᴴ * N - N * Rᴴ) := by
    rw [conjTranspose_add, conjTranspose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have a := ((w161593 r).2 Rᴴ N).2.1
  have c := ((w161593 r).2 N Rᴴ).2.1
  rw [((w161593 r).2 R R).2.2.1, n] at a c
  have l : ‖v821038 (Rᴴ * N - N * Rᴴ)‖ ≤ 2 * (b * ‖s‖ ^ 2) := by
    rw [map_sub]
    linarith [norm_sub_le (v821038 (Rᴴ * N)) (v821038 (N * Rᴴ))]
  rw [e, map_add, map_smul]
  refine le_trans (le_of_eq ?_) (w323815.low _ _ l)
  rw [norm_smul, norm_star]
  ring

theorem w452959 : w211864 → w064238 → v330102 → w590948 → w285585 → w350400 := by
  intro w161593 sl w222759 w553964 w398810 n d r θ hg p Φ ξ η t₀ N κ w611737 w942729 w570637 w341183 w586492 hN e0 hκ
  obtain ⟨F, hF⟩ : ∃ F, Φ t₀ = F := ⟨_, rfl⟩
  obtain ⟨s1, -, w624511, w886459⟩ := sl n d
  obtain ⟨hη, C₀, h₀⟩ := (w886459 Φ t₀ w611737).2.2 η w341183
  have w461042 : w232148 d (Φ t₀) := ⟨w611737.2.self_of_nhds, w942729⟩
  rw [hF] at w586492 hN e0 hκ h₀ w461042
  obtain ⟨B₁, B₂, C, δ, C0, δ0, fr⟩ := hg.frame F w461042
  obtain ⟨c, c0, hc⟩ := w323815.w236842 sl d (v821038 ∘ₗ θ F)
  have w838487 : w214054 d (fun t => Φ t - F) t₀ := ⟨fun α => by simpa only [coeff_sub] using (w611737.1 α).fun_sub analyticAt_const, w611737.2.mono fun t h => h.sub w461042.1⟩
  let w : Fin p → Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] ℂ := fun a => innerₛₗ ℂ (v821038 (N a)) ∘ₗ v821038
  obtain ⟨K, hK⟩ : ∃ K, K = |C₀| + size η := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ b, size (ξ b t₀) + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ a, 4 * (c * |C₀|) * ‖v821038 ((θ F η)ᴴ * N a - N a * (θ F η)ᴴ)‖ := ⟨_, rfl⟩
  have K0 : 0 ≤ K := hK ▸ add_nonneg (abs_nonneg _) (w323815.v585129 η)
  have w763331 : 0 ≤ L := hL ▸ add_nonneg (Finset.sum_nonneg fun _ _ => w323815.v585129 _) zero_le_one
  have w828684 : 0 ≤ Q := hQ ▸ Finset.sum_nonneg fun _ _ => by positivity
  have ev : ∀ M e : ℝ, 0 < e → ∀ᶠ t in 𝓝 t₀, M * ‖t - t₀‖ < e := fun M e h =>
    (Continuous.tendsto' (f := fun t => M * ‖t - t₀‖) (by fun_prop) t₀ 0 (by simp)).eventually_lt_const h
  have w058010 : ∀ᶠ t in 𝓝 t₀, ∀ b, (ξ b t).IsHomogeneous d ∧ size (ξ b t - ξ b t₀) < 1 := eventually_all.2 fun b => (w570637 b).2.and
    (((w624511 ℂ _ (ξ b) _ (w570637 b).2.self_of_nhds (w570637 b).2).1 (w886459 _ t₀ (w570637 b)).1).eventually_lt_const one_pos)
  refine w398810 p (fun t a b => w a (θ F (ξ b t)) + w a (B₁ (Φ t - F) (ξ b t)) + w a (B₂ (Φ t - F) (Φ t - F) (ξ b t))) _ t₀ κ
    (r * (C * K ^ 3 * L) + (Q + p * (6 * (C * K ^ 3) + 2 * (c * K) ^ 4)))
    (fun a b => (w222759 n d (w a ∘ₗ θ F) (B₁.compr₂ (w a)) (B₂.compr₂ (LinearMap.llcomp ℂ _ _ _ (w a)))).2 _ _ t₀ w838487 (w570637 b)) (by simpa only [hF] using w586492) ?_ ?_
  · simp only [hF, sub_self, map_zero, LinearMap.zero_apply, add_zero]
    exact e0
  filter_upwards [h₀, w838487.2, w058010, ev 1 1 one_pos, ev K δ δ0, ev (C * K ^ 3) 1 one_pos, ev (c * K) 1 one_pos] with t a1 a2 a3 w560602 w531508 w142267 a7
  obtain ⟨ζ, hζ⟩ : ∃ ζ, Φ t = F + ζ := ⟨_, (add_sub_cancel _ _).symm⟩
  simp only [hζ, add_sub_cancel_left] at a1 a2 ⊢
  generalize t - t₀ = s at *
  have u0 := norm_nonneg s
  rw [one_mul] at w560602
  have w747348 := a1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg _))
  have w959505 : size ζ ≤ K * ‖s‖ := by
    have := (s1 (ζ - s • η) (s • η) 1 0).2.1
    rw [sub_add_cancel, (s1 η η s 0).2.2] at this
    rw [hK]
    linarith [mul_le_mul_of_nonneg_left (pow_le_of_le_one u0 w560602.le two_ne_zero) (abs_nonneg C₀)]
  have w209388 : C * size ζ ^ 3 ≤ C * K ^ 3 * ‖s‖ ^ 3 := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (w323815.v585129 ζ) w959505 3) C0
  have w975244 : ‖v821038 (θ F ζ)‖ ≤ c * K * ‖s‖ := (hc ζ a2).trans ((mul_le_mul_of_nonneg_left w959505 c0).trans_eq (mul_assoc _ _ _).symm)
  have w748634 : ‖v821038 (θ F ζ)‖ ^ 4 ≤ (c * K) ^ 4 * ‖s‖ ^ 3 := (pow_le_pow_left₀ (norm_nonneg _) w975244 4).trans ((mul_pow _ _ _).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one u0 w560602.le (by norm_num)) (by positivity)))
  obtain ⟨U, V, du, cl⟩ := fr ζ a2 (w959505.trans_lt w531508)
  have lo := w553964 r p _ U V N (fun b => θ (F + ζ) (ξ b t)) _ du (fun a => ⟨by obtain ⟨x, e⟩ := (hN a).2; exact e ▸ hg.comm F ζ x w461042, (hN a).1⟩)
    (mul_nonneg C0 (pow_nonneg (w323815.v585129 ζ) 3)) (w209388.trans ((mul_le_mul_of_nonneg_left (pow_le_of_le_one u0 w560602.le three_ne_zero) (by positivity)).trans w142267.le)) (w975244.trans a7.le)
  have p1 : 0 ≤ r * (C * K ^ 3 * L) * ‖s‖ ^ 3 := by positivity
  have p2 : 0 ≤ (Q + p * (6 * (C * K ^ 3) + 2 * (c * K) ^ 4)) * ‖s‖ ^ 3 := by positivity
  refine ⟨_, fun a b => ?_, le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)) lo⟩
  · have x : size (ξ b t) ≤ L := by
      have := (s1 (ξ b t₀) (ξ b t - ξ b t₀) 1 0).2.1
      rw [add_sub_cancel] at this
      linarith [(a3 b).2, Finset.single_le_sum (fun b _ => w323815.v585129 (ξ b t₀)) (Finset.mem_univ b)]
    have y := ((w161593 r).2 _ 0).2.2.2.2.2 _ fun i j => (cl _ (a3 b).1 i j).trans (mul_le_mul w209388 x (w323815.v585129 _) (by positivity))
    have v := norm_inner_le_norm (𝕜 := ℂ) (v821038 (N a)) (v821038 (Vᴴ * θ (F + ζ) (ξ b t) * U - (θ F (ξ b t) + B₁ ζ (ξ b t) + B₂ ζ ζ (ξ b t))))
    rw [(hN a).1, one_mul] at v
    rw [← map_add, ← map_add]
    refine ((congrArg norm (map_sub (w a) _ _).symm).trans_le (v.trans y)).trans ?_
    linarith
  · have e : θ F ζ = s • θ F η + θ F (ζ - s • η) := by rw [map_sub, map_smul, add_sub_cancel]
    have x := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => w323815.w067924 w161593 (θ F η) (θ F (ζ - s • η)) (N a) s (hN a).1
      ((hc _ (a2.sub ((homogeneousSubmodule (Fin n) ℂ d).smul_mem s hη))).trans ((mul_le_mul_of_nonneg_left w747348 c0).trans_eq (mul_assoc _ _ _).symm))
    rw [← e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hQ] at x
    linarith [mul_le_mul_of_nonneg_right hκ (sq_nonneg ‖s‖), mul_le_mul_of_nonneg_left w209388 (p.cast_nonneg (α := ℝ)), mul_le_mul_of_nonneg_left w748634 (p.cast_nonneg (α := ℝ))]

end w341306.w776185
