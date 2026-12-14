import Mathlib

set_option autoImplicit false
open NumberField
namespace w675311.w801605

theorem int {K : Type} [Field K] (O : ValuationSubring K) {y : K} (h : IsIntegral ℤ y) : y ∈ O := by
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := O))
  exact z.2

theorem w225675 {K : Type} [Field K] [NumberField K] {x : K} (x0 : x ≠ 0) (hx : IsIntegral ℤ x) {H : ℝ} (H1 : 1 ≤ H)
    (h : ∀ ι : K →+* ℂ, ‖ι x‖ ≤ H) {r : ℕ} (hr : Module.finrank ℚ K ≤ r) :
    ∃ (n : ℕ) (y : K), 0 < n ∧ (n : ℝ) ≤ H ^ r ∧ IsIntegral ℤ y ∧ (n : K) = x * y := by
  obtain ⟨x, rfl⟩ : ∃ x' : 𝓞 K, (x' : K) = x := ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {x}))
  refine ⟨Ideal.absNorm (Ideal.span {x}), y, Nat.pos_of_ne_zero fun e => x0 ?_, ?_, y.2, ?_⟩
  · rw [Ideal.span_singleton_eq_bot.1 (Ideal.absNorm_eq_zero_iff.1 e)]
    rfl
  · have e := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K))
    rw [← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast, norm_prod] at e
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, e]
    refine le_trans (Finset.prod_le_prod₀ (g := fun _ => H) (fun _ _ => norm_nonneg _) fun σ _ => h σ.toRingHom) ?_
    rw [Finset.prod_const, Finset.card_univ, AlgHom.card]
    exact pow_le_pow_right₀ H1 hr
  · have := congrArg (algebraMap (𝓞 K) K) hy
    rwa [map_natCast, map_mul] at this

variable {K : Type} [Field K] (O : ValuationSubring K)

theorem v485831 {y c : K} {m : ℕ} (m0 : m ≠ 0) (hc : O.valuation c = 1) (h : y ^ m * c ∈ O) : y ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_mul, hc, mul_one, map_pow, pow_le_one_iff_of_nonneg zero_le m0] at h

theorem low {t n : K} {m : ℕ} (m0 : m ≠ 0) (t0 : t ≠ 0) (hn : n ∈ O) (h : t ^ m * n ∈ O) : t * n ∈ O := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0
  rcases O.mem_or_inv_mem t with a | a
  · exact mul_mem a hn
  · have := mul_mem (pow_mem a m) h
    rwa [pow_succ, inv_pow, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero m t0)] at this

theorem size {D n c k r : ℕ} {H : ℝ} (H1 : 1 ≤ H) (h : (D : ℝ) ≤ c * H ^ c) (hn : (n : ℝ) ≤ H ^ r) :
    ((D ^ k * n : ℕ) : ℝ) ≤ (c ^ k + (c * k + r) : ℕ) * H ^ (c ^ k + (c * k + r)) := by
  rw [Nat.cast_mul, Nat.cast_pow]
  refine (mul_le_mul (pow_le_pow_left₀ D.cast_nonneg h k) hn n.cast_nonneg (by positivity)).trans ?_
  rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, ← Nat.cast_pow]
  exact mul_le_mul (Nat.cast_le.2 (Nat.le_add_right _ _)) (pow_le_pow_right₀ H1 (Nat.le_add_left _ _)) (by positivity)
    (Nat.cast_nonneg _)

theorem v796793 {a m b q ρ B : ℝ} {u j : ℕ} (q0 : 0 < q) (w873201 : 0 < ρ) (h : ρ⁻¹ ^ j * a * (m / q) ^ (u * j) ≤ B ^ j * b) :
    a * m ^ (u * j) ≤ (B * q ^ u * ρ) ^ j * b := by
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ (q ^ u * ρ) ^ j by positivity)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
  rw [div_pow, mul_pow, ← pow_mul, inv_pow]
  field_simp

end w675311.w801605
