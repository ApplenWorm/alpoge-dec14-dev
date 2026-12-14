module
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

open scoped NumberField

open Module NumberField

variable {K : Type*} [Field K] [NumberField K]

private lemma w694983 (θ : 𝓞 K) {B : ℝ} (hθ : house (θ : K) ≤ B) {N : ℕ}
    (hN : 2 * B ≤ N) {n : ℤ} (hn : n ∈ Finset.Ioc (N : ℤ) (2 * N)) (τ : K →ₐ[ℚ] ℂ) :
    (N : ℝ) / 2 ≤ ‖τ (((n : 𝓞 K) - θ : 𝓞 K) : K)‖ ∧
      ‖τ (((n : 𝓞 K) - θ : 𝓞 K) : K)‖ ≤ 3 * N := by
  obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
  have hτ : ‖τ (θ : K)‖ ≤ B :=
    (norm_embedding_le_house (θ : K) τ.toRingHom).trans hθ
  have hB : 0 ≤ B := (house_nonneg _).trans hθ
  have w258206 : (N : ℝ) ≤ n := by exact_mod_cast hn1.le
  have w419106 : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn2
  have heq : τ (((n : 𝓞 K) - θ : 𝓞 K) : K) = (n : ℂ) - τ (θ : K) := by simp
  have hnorm : ‖((n : ℝ) : ℂ)‖ = n := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [heq, show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl]
  constructor
  · have := norm_sub_norm_le ((n : ℝ) : ℂ) (τ (θ : K))
    linarith
  · have := norm_sub_le ((n : ℝ) : ℂ) (τ (θ : K))
    linarith

theorem w303061 (θ : 𝓞 K) {B : ℝ} (hθ : house (θ : K) ≤ B) {N : ℕ} (hN : 2 * B ≤ N)
    {n : ℤ} (hn : n ∈ Finset.Ioc (N : ℤ) (2 * N)) :
    ((N : ℝ) / 2) ^ finrank ℚ K ≤ |(Algebra.norm ℤ ((n : 𝓞 K) - θ) : ℝ)| ∧
      |(Algebra.norm ℤ ((n : 𝓞 K) - θ) : ℝ)| ≤ (3 * N) ^ finrank ℚ K := by
  set x : 𝓞 K := (n : 𝓞 K) - θ with hx
  have w728137 : |(Algebra.norm ℤ x : ℝ)| = ∏ τ : K →ₐ[ℚ] ℂ, ‖τ (x : K)‖ := by
    rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, eq_ratCast, Complex.norm_ratCast,
      ← Algebra.coe_norm_int, Rat.cast_intCast]
  have hcard : (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).card = finrank ℚ K := by
    rw [Finset.card_univ, AlgHom.card]
  rw [w728137]
  constructor
  · calc ((N : ℝ) / 2) ^ finrank ℚ K = ∏ w354584 : K →ₐ[ℚ] ℂ, ((N : ℝ) / 2) := by
          rw [Finset.prod_const, hcard]
      _ ≤ ∏ τ : K →ₐ[ℚ] ℂ, ‖τ (x : K)‖ :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun τ _ => (w694983 θ hθ hN hn τ).1)
  · calc ∏ τ : K →ₐ[ℚ] ℂ, ‖τ (x : K)‖ ≤ ∏ w354584 : K →ₐ[ℚ] ℂ, (3 * (N : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun τ _ => (w694983 θ hθ hN hn τ).2)
      _ = (3 * N) ^ finrank ℚ K := by rw [Finset.prod_const, hcard]
