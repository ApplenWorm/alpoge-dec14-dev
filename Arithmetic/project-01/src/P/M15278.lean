import P.M02337

namespace w341306.w776185.w915989
open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace
variable {n d r : ℕ} {T : Type} {l : Filter T} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {v : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] W}
theorem v757872 (k : ∀ Y Z, ⟪v Y, v Z⟫_ℂ = trace (Yᴴ * Z) ∧ ‖v (Y * Z)‖ ≤ ‖v Y‖ * ‖v Z‖ ∧ ‖v Yᴴ‖ = ‖v Y‖ ∧ ‖v (Y * Z)‖ ^ 2 = ∑ j, w142498 (Y *ᵥ fun i => Z i j))
    {N U V : Matrix (Fin r) (Fin r) ℂ} {ε : ℝ} (h : w101243 N U V ε) :
    ‖v (Uᴴ * U - 1)‖ ≤ √(2 * ε * ‖v 1‖ ^ 2 * (2 * (1 + ε) * ‖v 1‖ ^ 2)) ∧ ‖v (Vᴴ * V - 1)‖ ≤ √(2 * ε * ‖v 1‖ ^ 2 * (2 * (1 + ε) * ‖v 1‖ ^ 2)) := by
  have s := fun Y => (k Y 1).2.2.2
  simp only [mul_one] at s
  have a : ‖v U‖ ^ 2 + ‖v V‖ ^ 2 ≤ 2 * (1 + ε) * ‖v 1‖ ^ 2 := by
    rw [s, s, s, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by rw [one_mulVec]; linarith [h.2.1 fun i => (1 : Matrix _ _ ℂ) i j, h.2.2 fun i => (1 : Matrix _ _ ℂ) i j]
  have b : ‖v (V - U)‖ ^ 2 ≤ 2 * ε * ‖v 1‖ ^ 2 := by
    have e : ⟪v V, v U⟫_ℂ = ⟪v 1, v 1⟫_ℂ := by rw [(k _ _).1, (k _ _).1, h.1, conjTranspose_one, one_mul]
    rw [map_sub, norm_sub_sq (𝕜 := ℂ), e, inner_self_eq_norm_sq]
    linarith
  have c : ∀ x y : ℝ, 0 ≤ x → x ≤ ‖v (V - U)‖ * y → y ^ 2 ≤ ‖v U‖ ^ 2 + ‖v V‖ ^ 2 → x ≤ √(2 * ε * ‖v 1‖ ^ 2 * (2 * (1 + ε) * ‖v 1‖ ^ 2)) := fun x y p q w =>
    Real.le_sqrt_of_sq_le (((pow_le_pow_left₀ p q 2).trans_eq (mul_pow _ _ _)).trans (mul_le_mul b (w.trans a) (sq_nonneg _) ((sq_nonneg _).trans b)))
  refine ⟨c _ ‖v U‖ (norm_nonneg _) ?_ (le_add_of_nonneg_right (sq_nonneg _)), c _ ‖v V‖ (norm_nonneg _) ?_ (le_add_of_nonneg_left (sq_nonneg _))⟩
  · rw [← h.1, ← sub_mul, ← conjTranspose_sub, map_sub v V, norm_sub_rev, ← map_sub, ← (k (U - V) 1).2.2.1]
    exact (k _ _).2.1
  · rw [← h.1, ← mul_sub, mul_comm, ← (k V 1).2.2.1]
    exact (k _ _).2.1
theorem w536605 {A : T → Matrix (Fin r) (Fin r) ℂ} {B : Matrix (Fin r) (Fin r) ℂ} (h : ∀ i j, ∃ e : T → ℝ, Tendsto e l (𝓝 0) ∧ ∀ᶠ t in l, ‖(A t - B) i j‖ ≤ e t) :
    Tendsto A l (𝓝 B) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => let ⟨_, a, b⟩ := h i j
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) b a)
theorem v046139 (sl : w064238) (w222759 : v330102) (w573381 : ∀ Y i j, ‖Y i j‖ ≤ ‖v Y‖)
    (k : ∀ Y Z, ⟪v Y, v Z⟫_ℂ = trace (Yᴴ * Z) ∧ ‖v (Y * Z)‖ ≤ ‖v Y‖ * ‖v Z‖ ∧ ‖v Yᴴ‖ = ‖v Y‖ ∧ ‖v (Y * Z)‖ ^ 2 = ∑ j, w142498 (Y *ᵥ fun i => Z i j))
    {θ : w704041 n → w704041 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ} (h : w467075 d r θ) {Φ ξ w005195 : T → w704041 n} {F η η' : w704041 n} (f : w209013 F) (a : w714145 d l Φ F)
    (b : w714145 d l ξ η) (b' : w714145 d l w005195 η') : Tendsto (fun t => ⟪v (θ (Φ t) (ξ t)), v (θ (Φ t) (w005195 t))⟫_ℂ) l (𝓝 ⟪v (θ F η), v (θ F η')⟫_ℂ) := by
  obtain ⟨B₁, B₂, C, δ, C0, δ0, h⟩ := h.frame F ⟨a.1, f⟩
  choose! U V u w using h
  have z : ∀ {Φ : T → w704041 n} {F}, w714145 d l Φ F → Tendsto (fun t => size (Φ t - F)) l (𝓝 0) := fun a => ((sl n d).2.2.1 T l _ _ a.1 a.2.1).1 a
  have g : ∀ᶠ t in l, (Φ t - F).IsHomogeneous d ∧ size (Φ t - F) < δ := (a.2.1.mono fun _ p => p.sub a.1).and ((z a).eventually_lt_const δ0)
  have p0 : ∀ G : w704041 n, 0 ≤ size G := fun G => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have m : ∀ {ξ : T → w704041 n} {η}, w714145 d l ξ η → Tendsto (fun t => (V (Φ t - F))ᴴ * θ (Φ t) (ξ t) * U (Φ t - F)) l (𝓝 (θ F η)) := fun {ξ η} b => w536605 fun i j => by
    obtain ⟨c, c0, e⟩ := (w222759 n d (entryLinearMap ℂ ℂ i j ∘ₗ θ F) (B₁.compr₂ (entryLinearMap ℂ ℂ i j))
      (B₂.compr₂ (LinearMap.llcomp ℂ _ _ _ (entryLinearMap ℂ ℂ i j)))).1
    refine ⟨fun t => (C * size (Φ t - F) ^ 3 + c * size (Φ t - F) + c * size (Φ t - F) ^ 2) * (size (ξ t - η) + size η) + c * size (ξ t - η), ?_, ?_⟩
    · simpa using ((((((z a).pow 3).const_mul C).add ((z a).const_mul c)).add (((z a).pow 2).const_mul c)).mul ((z b).add_const (size η))).add ((z b).const_mul c)
    filter_upwards [g, b.2.1] with t g q
    have x := w _ g.1 g.2 _ q i j
    have y : size (ξ t) ≤ size (ξ t - η) + size η := by simpa using ((sl n d).1 (ξ t - η) η 0 0).2.1
    have e0 : ‖θ F (ξ t - η) i j‖ ≤ _ := (e _ _ g.1 (q.sub b.1)).1
    have e1 : ‖B₁ (Φ t - F) (ξ t) i j‖ ≤ _ := (e _ _ g.1 q).2.1
    have e2 : ‖B₂ (Φ t - F) (Φ t - F) (ξ t) i j‖ ≤ _ := (e _ _ g.1 q).2.2
    rw [add_sub_cancel] at x
    have := p0 (Φ t - F)
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left y (by positivity)) _)
    rw [add_mul, add_mul]
    refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le x e1) e2) e0)
    rw [map_sub (θ F)]
    simp only [Matrix.sub_apply, Matrix.add_apply]
    ring
  have e : Tendsto (fun t => √(2 * (C * size (Φ t - F) ^ 3) * ‖v 1‖ ^ 2 * (2 * (1 + C * size (Φ t - F) ^ 3) * ‖v 1‖ ^ 2))) l (𝓝 0) :=
    (Continuous.tendsto' (f := fun s : ℝ => √(2 * (C * s ^ 3) * ‖v 1‖ ^ 2 * (2 * (1 + C * s ^ 3) * ‖v 1‖ ^ 2))) (by fun_prop) 0 0 (by simp)).comp (z a)
  have w410407 := w536605 fun i j => ⟨_, e, g.mono fun t g => (w573381 _ i j).trans (v757872 k (u _ g.1 g.2)).1⟩
  have tV := w536605 fun i j => ⟨_, e, g.mono fun t g => (w573381 _ i j).trans (v757872 k (u _ g.1 g.2)).2⟩
  have t := (continuous_id.matrix_trace.tendsto _).comp (((((continuous_id.matrix_conjTranspose.tendsto _).comp (m b)).mul w410407).mul (m b')).mul tV)
  rw [(k _ _).1]
  simp only [id, mul_one] at t
  refine t.congr' (g.mono fun t g => ?_)
  have o := _root_.mul_eq_one_comm.1 (u _ g.1 g.2).1
  have o' := congrArg conjTranspose o
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at o'
  simp only [Function.comp, (k _ _).1, conjTranspose_mul, conjTranspose_conjTranspose]
  generalize U (Φ t - F) = U at o o'
  generalize V (Φ t - F) = V at o o'
  rw [show ∀ A B : Matrix (Fin r) (Fin r) ℂ, Uᴴ * (A * V) * (Uᴴ * U) * (Vᴴ * B * U) * (Vᴴ * V) = Uᴴ * (A * (V * Uᴴ) * (U * Vᴴ) * B * (U * Vᴴ) * V) from
    fun A B => by simp only [mul_assoc], trace_mul_comm, mul_assoc _ V, o, o']
  simp only [mul_one]
end w341306.w776185.w915989
