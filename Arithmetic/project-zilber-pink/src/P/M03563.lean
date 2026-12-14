import P.M96533
import P.M94276

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w209888.w417231
open Matrix MvPolynomial Metric
variable {D : w063846}

theorem w106452 (w779923 : w473236) (k₀ : ℕ) : ∃ c : ℕ, ∀ (κ : Type) (θ : w295602 D.n ℝ → κ → ℂ) V y e (X W : ℝ) (Y : ℕ), 2 ≤ X → Y ≤ X → 1 ≤ W →
    W ≤ Real.exp X → w417231 θ V y e W Y → ∃ I : Fin (e + 1) → κ, ∀ (j : ℕ) (Φ : MvPolynomial (Fin (e + 1)) ℂ), Φ.IsHomogeneous j →
      (∀ α (N : ℕ), w833697 D N α → ((k₀ * N : ℕ) : ℝ) ≤ Real.exp ((X + j) ^ c) → w343542 α *ᵥ y - y ∈ w398963 V →
        eval (θ (w343542 α *ᵥ y) ∘ I) Φ = 0) → Φ = 0 := by
  choose c₀ h0 using w952376 w779923
  obtain ⟨c₁, h1⟩ := Finite.exists_le fun m : Fin (D.n + 1) => c₀ m
  obtain ⟨c, hc⟩ := w240538 (Polynomial.C (k₀ : ℝ) + Polynomial.C (D.n : ℝ) *
    (2 * (Polynomial.X * (12 + 3 * Polynomial.X + 2 * Polynomial.X + Polynomial.X ^ c₁ + 1) + Polynomial.X)))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one] at hc
  refine ⟨c, fun κ θ V y e X W Y w468464 w130497 w352017 w792806 ⟨m, I, Ψ, w544947, d, b, r, p⟩ => ⟨I, fun j Φ hΦ z => ?_⟩⟩
  have w271445 : (0 : ℝ) ≤ j := j.cast_nonneg
  have w059768 : (j : ℝ) + 2 ≤ X + j := by linarith
  replace w130497 : Y ≤ X + j := by linarith
  replace w792806 : W ≤ Real.exp (X + j) := w792806.trans (Real.exp_le_exp.2 (by linarith))
  replace hc := hc (X + j) (by linarith)
  generalize X + j = Z at w059768 w130497 w792806 hc z
  have w752523 : 0 ≤ Z := by linarith
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have l1 : 12 * W ^ 3 * (j + 1) ^ 2 * Real.exp ((j + 2) ^ c₀ m) ≤ Real.exp (12 + 3 * Z + 2 * Z + Z ^ c₁) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    refine mul_le_mul (mul_le_mul (mul_le_mul (ex 12) ((pow_le_pow_left₀ (by linarith) w792806 3).trans_eq (Real.exp_nat_mul Z 3).symm)
      (by positivity) (by positivity)) ((pow_le_pow_left₀ (by positivity) (le_trans (by linarith) (ex Z)) 2).trans_eq
        (Real.exp_nat_mul Z 2).symm) (by positivity) (by positivity)) (Real.exp_le_exp.2 ((pow_le_pow_left₀ (by positivity) w059768 _).trans
          (pow_le_pow_right₀ (by linarith) (h1 ⟨m, Nat.lt_succ_of_le w544947⟩)))) (by positivity) (by positivity)
  have u0 : 0 ≤ 12 + 3 * Z + 2 * Z + Z ^ c₁ := by positivity
  generalize 12 + 3 * Z + 2 * Z + Z ^ c₁ = u at l1 u0 hc
  have w079641 : (⌈Real.exp u⌉₊ : ℝ) ≤ Real.exp (u + 1) := by
    have a1 := Nat.ceil_lt_add_one (Real.exp_pos u).le
    have a2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos u).le
    rw [Real.exp_add]
    linarith [Real.one_le_exp u0]
  refine h0 m e j ⌈Real.exp u⌉₊ W Ψ Φ w352017 d b r hΦ (l1.trans (Nat.le_ceil _)) fun ν hν => ?_
  obtain ⟨α, N, n1, w570428, w074350, s, -, w809400⟩ := p ν _ (Nat.ceil_pos.2 (Real.exp_pos u)) hν
  rw [w809400, w615984 hΦ, z α N w570428 (le_trans ?_ (Real.exp_le_exp.2 hc)) w074350, mul_zero]
  have w166225 : (⌈Real.exp u⌉₊ : ℝ) ^ Y * W ≤ Real.exp (Z * (u + 1) + Z) := by
    rw [Real.exp_add]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) w079641 Y).trans ((Real.exp_nat_mul _ Y).symm.trans_le (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right w130497 (by positivity))))) w792806 (by linarith) (by positivity)
  rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (ex _) (n1.trans (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) w166225 2).trans_eq
    (Real.exp_nat_mul _ 2).symm) _)) (by positivity) (by positivity)

end w581521.w209888.w417231
