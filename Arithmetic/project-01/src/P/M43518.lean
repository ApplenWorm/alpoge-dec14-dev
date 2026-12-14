import P.M42699
set_option autoImplicit false

open Matrix
open scoped InnerProductSpace

namespace w341306.w776185.v773960
theorem v952775 {x a b c n p p' w g g' u k k' τ ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (t0 : 0 ≤ τ) (t1 : τ ≤ 1) (n0 : 0 ≤ n) (h1 : 0 ≤ p') (h2 : 0 ≤ g') (h3 : 0 ≤ k')
    (a1 : x ≤ a + b - c + ε * a) (a2 : a ≤ n + p - p' + ε * n) (a3 : b ≤ p + g - g' + ε * p) (w560602 : u ≤ w + k - k' + ε * w) (w531508 : 2 * w ≤ c + u)
    (s1 : p ≤ τ * n) (s2 : g ≤ τ * p) (w624511 : w ≤ n * τ) (w886459 : k ≤ τ * w) : x ≤ (1 + 6 * ε + 2 * τ ^ 2) * n - (p' - 2 * p + w) := by
  have w277002 : τ * n ≤ n := mul_le_of_le_one_left n0 t1
  have w747348 : ε * n ≤ n := mul_le_of_le_one_left n0 e1
  have w583709 := mul_le_mul_of_nonneg_left s1 t0
  have w462446 := mul_le_mul_of_nonneg_left w624511 t0
  have w810668 := mul_le_mul_of_nonneg_left (s1.trans w277002) e0
  have w623347 := mul_le_mul_of_nonneg_left (show w ≤ n by linarith) e0
  have w355749 := mul_le_mul_of_nonneg_left (show a ≤ 3 * n by linarith) e0
  linarith
theorem v537254 {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] E)
    (hi : ∀ Y Z, ⟪v Y, v Z⟫_ℂ = trace (Yᴴ * Z)) (hm : ∀ Y Z, ‖v (Y * Z)‖ ≤ ‖v Y‖ * ‖v Z‖) (hs : ∀ Y, ‖v Yᴴ‖ = ‖v Y‖)
    {ν : (Fin r → ℂ) → ℝ} (hc : ∀ Y Z, ‖v (Y * Z)‖ ^ 2 = ∑ j, ν (Y *ᵥ fun i => Z i j)) (T N U V : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ)
    (h : Vᴴ * U = 1 ∧ (∀ β, ν (U *ᵥ β) ≤ ν β + ν (Tᴴ *ᵥ β) - ν (T *ᵥ β) + ε * ν β) ∧ ∀ β, ν (V *ᵥ β) ≤ ν β + ν (T *ᵥ β) - ν (Tᴴ *ᵥ β) + ε * ν β) (c : Commute T N)
    (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (t1 : ‖v T‖ ≤ 1) :
    ‖v (V * N * Uᴴ)‖ ^ 2 ≤ (1 + 6 * ε + 2 * ‖v T‖ ^ 4) * ‖v N‖ ^ 2 - ‖v (Tᴴ * N - N * Tᴴ)‖ ^ 2 := by
  have col : ∀ A B C : Matrix (Fin r) (Fin r) ℂ, (∀ β, ν (A *ᵥ β) ≤ ν β + ν (B *ᵥ β) - ν (C *ᵥ β) + ε * ν β) → ∀ Z,
      ‖v (A * Z)‖ ^ 2 ≤ ‖v Z‖ ^ 2 + ‖v (B * Z)‖ ^ 2 - ‖v (C * Z)‖ ^ 2 + ε * ‖v Z‖ ^ 2 := fun A B C q Z => by
    have h1 : ‖v Z‖ ^ 2 = ∑ j, ν fun i => Z i j := by simpa only [one_mulVec, Matrix.one_mul] using hc 1 Z
    rw [hc A, hc B, hc C, h1, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => q _
  have sq : ∀ Y Z, ‖v (Y * Z)‖ ^ 2 ≤ ‖v Y‖ ^ 2 * ‖v Z‖ ^ 2 := fun Y Z => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm Y Z) 2
  have low : ∀ Z, 2 * ‖v Z‖ ^ 2 ≤ ‖v (V * Z)‖ ^ 2 + ‖v (U * Z)‖ ^ 2 := fun Z => by
    have e : ⟪v (V * Z), v (U * Z)⟫_ℂ = ⟪v Z, v Z⟫_ℂ := by
      rw [hi, hi, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, h.1, Matrix.one_mul]
    have q := norm_sub_sq (𝕜 := ℂ) (v (V * Z)) (v (U * Z))
    rw [e, inner_self_eq_norm_sq] at q
    linarith [sq_nonneg ‖v (V * Z) - v (U * Z)‖]
  have e : ⟪v (Tᴴ * N), v (N * Tᴴ)⟫_ℂ = ⟪v (T * N), v (T * N)⟫_ℂ := by
    rw [hi, hi]
    calc trace ((Tᴴ * N)ᴴ * (N * Tᴴ)) = trace (Nᴴ * (T * N) * Tᴴ) := by simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = trace (Tᴴ * (Nᴴ * (T * N))) := trace_mul_comm _ _
      _ = trace ((N * T)ᴴ * (T * N)) := by rw [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [← c.eq]
  have f : ∀ A X, ‖v (A * Xᴴ)‖ = ‖v (X * Aᴴ)‖ := fun A X => by rw [← hs (X * Aᴴ), conjTranspose_mul, conjTranspose_conjTranspose]
  have a1 := col U Tᴴ T h.2.1 (V * N)ᴴ
  rw [f U (V * N), f Tᴴ (V * N), f T (V * N), hs, conjTranspose_conjTranspose, Matrix.mul_assoc V N T, ← c.eq, Matrix.mul_assoc V N Tᴴ] at a1
  have w624511 := sq N Tᴴ
  have w886459 := sq Tᴴ (N * Tᴴ)
  rw [hs T] at w624511 w886459
  rw [map_sub, norm_sub_sq (𝕜 := ℂ), e, inner_self_eq_norm_sq, show ‖v T‖ ^ 4 = (‖v T‖ ^ 2) ^ 2 by ring]
  exact v952775 e0 e1 (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) t1) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) a1 (col V T Tᴴ h.2.2 N)
    (col V T Tᴴ h.2.2 (T * N)) (col U Tᴴ T h.2.1 (N * Tᴴ)) (low _) (sq T N) (sq T _) w624511 w886459
end w341306.w776185.v773960
theorem w341306.w776185.w951812 : w341306.w776185.w211864 → w341306.w776185.w032893 := fun h r T N U V ε =>
  w341306.w776185.v773960.v537254 w341306.w776185.v821038 (fun Y Z => ((h r).2 Y Z).1) (fun Y Z => ((h r).2 Y Z).2.1) (fun Y => ((h r).2 Y Y).2.2.1) (fun Y Z => ((h r).2 Y Z).2.2.2.1) T N U V ε
