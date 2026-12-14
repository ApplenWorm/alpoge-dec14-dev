import Mathlib
import P.M08264
import P.M28472
import P.M05590
import P.M69284
import P.M64436

namespace v648205

namespace w052580

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem w119993 {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s * w776069 N K s = ∏ χ : DirichletCharacter ℂ N, χ.LFunction s := by
  have hN : N ≠ 0 := NeZero.ne N
  have hs0 : 0 < s.re := by linarith
  have hsum : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)),
      LSeriesSummable
        (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s :=
    fun χ _ ↦ w137958 χ hs
  have w990265 : (fun n : ℕ ↦ (v481545.w253713 K n : ℂ) / (Real.log n : ℂ)) =
      (∑ χ : DirichletCharacter ℂ N,
        fun n : ℕ ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) +
      fun n : ℕ ↦ (w005992 N K n : ℂ) / (Real.log n : ℂ) := by
    funext n
    rw [Pi.add_apply, Finset.sum_apply, w469033 (N := N) n, add_div,
      Finset.sum_div]
  have hL : LSeries (fun n : ℕ ↦ (v481545.w253713 K n : ℂ) / (Real.log n : ℂ)) s =
      ∑ χ : DirichletCharacter ℂ N,
        LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s +
      LSeries (fun n : ℕ ↦ (w005992 N K n : ℂ) / (Real.log n : ℂ)) s := by
    rw [w990265, LSeries_add (LSeriesSummable.sum hsum) (w198578 hN hs0),
      LSeries_sum hsum]
  rw [v481545.w190263 hs, w736161 hN hs0, hL, ← Complex.exp_add,
    add_neg_cancel_right, Complex.exp_sum]
  exact Finset.prod_congr rfl fun χ _ ↦ (w489747 χ hs).symm

end w052580

end v648205
