import Mathlib
import P.M33870
import P.M62015
import P.M61691
import P.M71685
import P.M26335
import P.M58045
import P.M26184
import P.M13335

namespace v648205
namespace w122608

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem w561173 (σ : Gal(L/K)) (n : ℕ) :
    (w636409.w199976 σ n : ℝ) ≤
      w732168 σ * Module.finrank ℚ L * (if IsPrimePow n then (1 : ℝ) else 0) := by
  have hG : (0 : ℝ) < Nat.card Gal(L/K) := by exact_mod_cast Nat.card_pos
  have hC : (1 : ℝ) ≤ ({τ | IsConj σ τ} : Set Gal(L/K)).ncard := by
    have : 0 < ({τ | IsConj σ τ} : Set Gal(L/K)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨σ, IsConj.refl σ⟩
    exact_mod_cast this
  have hL : (0 : ℝ) ≤ Module.finrank ℚ L := by positivity
  have hD : (0 : ℝ) ≤ w732168 σ * Module.finrank ℚ L := by
    unfold w732168; positivity
  rcases lt_or_ge n 2 with hn | hn
  · have h0 : w636409.w199976 σ n = 0 := by
      unfold w636409.w199976
      convert Set.ncard_empty (HeightOneSpectrum (𝓞 K)) using 2
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ w573381
      interval_cases n
      · exact v.ne_bot (Ideal.absNorm_eq_zero_iff.1 w573381)
      · exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 w573381)
    rw [h0]; simp only [Nat.cast_zero]
    split_ifs <;> nlinarith
  · have w463900 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have h1 := w636409.w449189 σ n
    have h2 := w636409.w556493 σ n
    have hc0 : (0 : ℝ) ≤ w636409.w199976 σ n := Nat.cast_nonneg _
    have h3 : (Nat.card Gal(L/K) : ℝ) * ((w636409.w199976 σ n : ℝ) * Real.log n) ≤
        Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n :=
      le_trans (mul_le_mul_of_nonneg_left h1 hG.le) h2
    split_ifs with hpp
    · have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
        ArithmeticFunction.vonMangoldt_le_log
      have h4 : (Nat.card Gal(L/K) : ℝ) * (w636409.w199976 σ n : ℝ) ≤ Module.finrank ℚ L := by
        have : (Nat.card Gal(L/K) : ℝ) * (w636409.w199976 σ n : ℝ) * Real.log n ≤
            Module.finrank ℚ L * Real.log n := by
          nlinarith [mul_le_mul_of_nonneg_left hΛ hL]
        exact le_of_mul_le_mul_right this w463900
      have h5 : (w636409.w199976 σ n : ℝ) ≤ Module.finrank ℚ L / Nat.card Gal(L/K) := by
        rw [le_div_iff₀ hG]; linarith
      have w911673 : Module.finrank ℚ L / (Nat.card Gal(L/K) : ℝ) ≤
          w732168 σ * Module.finrank ℚ L := by
        unfold w732168
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hG]
        nlinarith
      linarith
    · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
        ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp
      rw [hΛ, mul_zero] at h3
      have : (w636409.w199976 σ n : ℝ) * Real.log n ≤ 0 := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_pos hG hcon]
      have : (w636409.w199976 σ n : ℝ) ≤ 0 := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_pos hcon w463900]
      simp only [mul_zero]
      exact this

theorem w364520 (σ : Gal(L/K)) (x : ℝ) (hx : 0 ≤ x) :
    (w092037 (w698405 σ) x : ℝ) ≤
      w732168 σ * Module.finrank ℚ L * (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) := by
  rw [w636409.w555996, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have := w561173 σ n
  split_ifs at this ⊢ <;> simpa using this

end w122608
end v648205
