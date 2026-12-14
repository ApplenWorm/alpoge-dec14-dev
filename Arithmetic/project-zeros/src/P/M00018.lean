import Mathlib
import P.M33870
import P.M00242
import P.M64010
import P.M24093

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

theorem w456862 {K : Type*} [Field K] [NumberField K] (c : w043154 K) :
    ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖c.w040367 s‖ ≤ C := by
  set N : ℕ → ℂ := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) with hN
  have hS : LSeriesSummable N 2 :=
    v648205.v481545.w728293 (K := K) (s := 2) (by norm_num)
  have hSn : Summable (fun n ↦ ‖LSeries.term N 2 n‖) := hS.norm
  refine ⟨∑' n, ‖LSeries.term N 2 n‖, fun s hs => ?_⟩
  have hbound : ∀ n, ‖LSeries.term c.coeff s n‖ ≤ ‖LSeries.term N 2 n‖ := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [LSeries.norm_term_eq, LSeries.norm_term_eq, if_neg hn.ne', if_neg hn.ne']
      have h1 : ‖c.coeff n‖ ≤ ‖N n‖ := by
        rw [hN]
        simp only [Complex.norm_natCast]
        exact v648205.w043154.w016108 c n
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : (n : ℝ) ^ (2 : ℂ).re ≤ (n : ℝ) ^ s.re := by
        apply Real.rpow_le_rpow_of_exponent_le hn1
        simpa using hs
      have hpos : 0 < (n : ℝ) ^ (2 : ℂ).re := Real.rpow_pos_of_pos (by linarith) _
      exact div_le_div₀ (norm_nonneg _) h1 hpos h2
  have hSc : Summable (fun n ↦ ‖LSeries.term c.coeff s n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hSn
  show ‖LSeries c.coeff s‖ ≤ _
  calc ‖LSeries c.coeff s‖ = ‖∑' n, LSeries.term c.coeff s n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term c.coeff s n‖ := norm_tsum_le_tsum_norm hSc
    _ ≤ ∑' n, ‖LSeries.term N 2 n‖ := Summable.tsum_le_tsum hbound hSc hSn

end w838313

end v648205
