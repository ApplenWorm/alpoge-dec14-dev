import P.M82765
import P.M34463
import P.M61877
import P.M62845

section

noncomputable section

namespace w403962.w693281

open NumberField w403962.w960799 Polynomial

variable {F : Type} [Field F] [NumberField F]

private theorem w449299 : 1 ≤ w439130.v896959.w627752 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold w439130.v896959.w627752
  linarith [Real.log_nonneg h]

private theorem w191515 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  rw [← w960799.w607883, ← w960799.w497620,
    ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

private theorem w507271 {d : ℕ} (hd : Module.finrank ℚ F = d) (θ : F) (f : ℤ[X])
    (w159613 : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ max 1 (house θ) ^ d * 2 ^ d := by
  have hc := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  have e : ‖algebraMap ℤ ℚ (f.coeff i)‖ = |(f.coeff i : ℝ)| := by simp [Int.norm_eq_abs]
  rw [w159613, coeff_map, e, hd, max_comm] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_two_pow d (d / 2))
    (by positivity))

private theorem w352283 (θ : F) (f : ℤ[X]) {d : ℕ} (w795580 : f.natDegree = d)
    (hd : 0 < d) {M H : ℝ} (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (hH : 1 ≤ H) (hθ : house θ ≤ H) :
    house (aeval θ (derivative f)) ≤ d * (d * M * H ^ (d - 1)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [aeval_eq_sum_range' hlt]
  refine (house_sum_le_sum_house _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_).trans
    (by rw [Finset.card_range, nsmul_eq_mul])
  rw [Finset.mem_range] at hi
  rw [zsmul_eq_mul]
  refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hM))
  · rw [house_intCast, coeff_derivative]
    push_cast
    rw [abs_mul, mul_comm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ i + 1)]
    exact mul_le_mul (by exact_mod_cast Nat.succ_le_of_lt hi) (hc _) (abs_nonneg _) (by positivity)
  · rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) hθ _).trans (pow_le_pow_right₀ hH (by omega))

private theorem w213352 {d : ℕ} (hd : 0 < d) {N : ℤ} {H L : ℝ} (hH : 1 ≤ H)
    (hL : 1 ≤ L) (w463900 : Real.log H ≤ 2 * (d + 1) * L)
    (hN : |(N : ℝ)| ≤ (d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :
    w439130.v023688 N ≤ 4 * (d + 1) ^ 3 * L := by
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB : (1 : ℝ) ≤ d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1)) :=
    one_le_mul_of_one_le_of_one_le w110546 (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le w110546 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH)
        (one_le_pow₀ one_le_two))) (one_le_pow₀ hH))
  have w837082 : Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) =
      d * (2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Nat.cast_sub hd, Nat.cast_one]
    ring
  have w760782 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have w667311 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have w817660 : 2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H ≤
      (4 * (d : ℝ) ^ 2 + 5 * d - 2) * L := by
    nlinarith [mul_le_mul_of_nonneg_left w463900 (by linarith : (0 : ℝ) ≤ 2 * d - 1),
      mul_le_mul_of_nonneg_left w667311 (by positivity : (0 : ℝ) ≤ d)]
  calc w439130.v023688 N ≤ Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :=
        Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB) hN)
    _ ≤ d * ((4 * (d : ℝ) ^ 2 + 5 * d - 2) * L) := by
        rw [w837082]
        exact mul_le_mul_of_nonneg_left w817660 (by positivity)
    _ ≤ 4 * (d + 1) ^ 3 * L := by nlinarith

theorem w625975 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (hd : Module.finrank ℚ F = d) (w295639 : f.Monic) (w795580 : f.natDegree = d)
    (w432456 : Polynomial.aeval θ f = 0) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * w439130.v896959.w627752 F) :
    ∃ Δ : ℤ, Δ ≠ 0 ∧
      (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      w439130.v023688 Δ ≤ 4 * (d + 1) ^ 3 * w439130.v896959.w627752 F ∧
      ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have w350140 : 0 < d := hd ▸ Module.finrank_pos
  have w647452 := w960799.w011639 d θ hind
  have w369937 : aeval (θ : F) f = 0 := by rw [← w960799.w219833, w432456]; rfl
  obtain ⟨N, hN, A, B, hAB⟩ :=
    w960799.w990415 d (θ : F) w647452 hd w350140 f w295639 w795580 w369937
  have w099030 : (((-1) ^ (d * (d - 1) / 2) * N : ℤ) : ℚ) =
      Algebra.discr ℚ (w960799.w595849 d (θ : F) w647452 hd w350140).basis := by
    rw [w960799.w628585 d (θ : F) w647452 hd w350140 f w295639 w795580 w369937, ← hN]
    push_cast
    rfl
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A,
    C ((-1) ^ (d * (d - 1) / 2)) * B, by rw [C_mul, ← hAB]; ring⟩, ?_,
    w960799.w858895 d θ w647452 hd w350140 f w295639 w795580 w432456 _ w099030⟩
  · have := Algebra.discr_not_zero_of_basis ℚ
      (w960799.w595849 d (θ : F) w647452 hd w350140).basis
    rw [← w099030] at this
    exact_mod_cast this
  · have hH := le_max_left 1 (house (θ : F))
    have w115161 := w352283 (θ : F) f w795580 w350140
      (w507271 hd _ f (w960799.w474095 d (θ : F) w647452 f w295639 w795580 w369937)) hH
      (le_max_right _ _)
    have hnorm : ((Algebra.norm ℤ (aeval θ (derivative f)) : ℤ) : ℚ) = N := by
      rw [Algebra.coe_norm_int, w960799.w219833, hN]
    have hN' := w191515 (aeval θ (derivative f))
    rw [Int.cast_injective hnorm, w960799.w219833, hd] at hN'
    replace hN' := hN'.trans (pow_le_pow_left₀ (house_nonneg _) w115161 _)
    have w997474 : w439130.v023688 ((-1) ^ (d * (d - 1) / 2) * N) = w439130.v023688 N := by
      simp only [w439130.v023688, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul]
    rw [w997474]
    exact w213352 w350140 hH w449299 hθ hN'

end w403962.w693281
