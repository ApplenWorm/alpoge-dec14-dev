import Mathlib
import P.M33870
import P.M20871
import P.M58045
import P.M64436
import P.M71685
import P.M43030

namespace v648205
namespace w636409

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma w796540 {f : ℕ → ℂ} {s : ℂ} (hf : LSeriesSummable f s) :
    LSeriesSummable (fun n ↦ f n / (Real.log n : ℂ)) s := by
  have hn : Summable (fun n ↦ ‖LSeries.term f s n‖) := summable_norm_iff.mpr hf
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_norm_bounded (hn.mul_left (Real.log 2)⁻¹) (fun n ↦ ?_)
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> (simp [LSeries.term]; try positivity)
  · have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast h)
    have w143865 : n ≠ 0 := by omega
    simp only [LSeries.term, w143865, ite_false]
    rw [div_right_comm, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h2 hl) (norm_nonneg _)

theorem w249794 (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta L s = ∏ ψ ∈ w203552 K L, (w043416 hr ψ).w040367 s := by
  have hsum : ∀ ψ ∈ w203552 K L,
      LSeriesSummable (fun n ↦ (w043416 hr ψ).v471415 n / (Real.log n : ℂ)) s :=
    fun ψ _ ↦ w796540 (w043154.w315403 _ hs)
  rw [v481545.w190263 hs,
    Finset.prod_congr rfl (fun ψ _ ↦ w043154.w619656 (w043416 hr ψ) hs),
    ← Complex.exp_sum, ← LSeries_sum hsum]
  congr 1
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  simp only [Finset.sum_apply]
  rw [← Finset.sum_div, ← w481662 hr hab n]

end

end w636409
end v648205
