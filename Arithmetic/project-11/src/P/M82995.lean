import P.M17556
import P.M31941

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

private theorem w303155 (x : ℝ) (hx : 0 ≤ x) : 3360 * x ^ 6 ≤ (x + 2) ^ 10 := by
  have h : 0 ≤ x ^ 10 + 20 * x ^ 9 + 180 * x ^ 8 + 960 * x ^ 7 + 8064 * x ^ 5 + 13440 * x ^ 4 +
      15360 * x ^ 3 + 11520 * x ^ 2 + 5120 * x + 1024 := by positivity
  nlinarith [h]

theorem w374670 : w259900 := by
  intro K _ _ δ Λ L M i Ω _ _ w775528 y A hM hA
  have hδ : 1 ≤ δ := by
    rcases Nat.eq_zero_or_pos δ with h0 | h
    · exfalso
      have hg : M.g = 1 := (Polynomial.Monic.natDegree_eq_zero M.monic).1
          (by have := M.degree; omega)
      have h1 := hM.1
      rw [hg] at h1
      simp [v080867] at h1
    · exact h
  obtain ⟨hd, hd', hh⟩ := w747452 M hδ A hA.1 fun j => (hA.2 j).1
  refine ⟨w668750 M δ (2 * δ ^ 4) A, ?_, ?_⟩
  · have hL : 0 ≤ L := ((hA.2 0).2 0).trans' (Real.log_nonneg (le_max_left _ _))
    have hΛ : 0 ≤ Λ := ((M.sized.1.2 0).2 0).trans' (Real.log_nonneg (le_max_left _ _))
    refine w739372 (by positivity) hd hd' (hh.trans ?_)
    have hx : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
    have w754179 := w303155 (δ : ℝ) (by positivity)
    have h3 : (δ : ℝ) ^ 3 ≤ (δ : ℝ) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
    have h5 : (δ : ℝ) ^ 5 ≤ (δ : ℝ) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
    have w911673 : 0 ≤ (δ : ℝ) ^ 6 * Λ := by positivity
    calc Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * w154556 A
        ≤ Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * (((2 * δ ^ 3 : ℕ) + 1) ^ 2 * Real.exp L) :=
          mul_le_mul_of_nonneg_left (w427196 hA) (Real.exp_pos _).le
      _ ≤ Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * (Real.exp
          (2 * δ ^ 3 : ℕ) ^ 2 * Real.exp L) := by
          gcongr
          exact Real.add_one_le_exp _
      _ ≤ Real.exp (L + (δ + 2) ^ 10 * (Λ + 1)) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right w754179 hΛ, mul_le_mul_of_nonneg_right h5 hΛ]
  · have h := w337378 M i w775528 y hM δ (2 * δ ^ 4) A
    rwa [show δ * (2 * δ ^ 4) + 1 = 2 * δ ^ 5 + 1 by ring] at h

end w403962.w578840
