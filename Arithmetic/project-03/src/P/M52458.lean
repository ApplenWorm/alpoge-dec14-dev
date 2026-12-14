module
public import P.M48537

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem w492978 {n : ℕ} (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ = 1) : 1 ≤ w126728 x := by
  unfold w126728
  have hI : ∀ w : InfinitePlace K, 1 ≤ w467041 w x := fun w => by
    unfold w467041
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) i₀ (by rw [h1, map_one])
  have hF : ∀ v : FinitePlace K, 1 ≤ w369295 v x := fun v => by
    unfold w369295
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) i₀ (by rw [h1, map_one])
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)

theorem w355536 {n : ℕ} (α : Fin n → K) : 0 ≤ w819823 α := by
  unfold w819823 v818239
  exact div_nonneg (Real.log_nonneg (w492978 _ 0 (by simp))) (Nat.cast_nonneg _)

theorem w441119 : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h

theorem w440734 {n : ℕ} (x : Fin n → ℤ) (hx : x ≠ 0) : 1 ≤ w646365 x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h1 : (1 : ℝ) ≤ |(x i : ℝ)| := by
    have h : (1 : ℤ) ≤ |x i| := Int.one_le_abs hi
    rw [← Int.cast_abs]
    exact_mod_cast h
  unfold w646365
  exact le_ciSup_of_le (Finite.bddAbove_range fun i => |(x i : ℝ)|) i h1

theorem w919407 : w895455 :=
  ⟨fun F _ _ _ α => ⟨w355536 α, by
      unfold w802410
      linarith [w441119 (K := F)]⟩,
    fun _ x hx => w440734 x hx⟩

end w439130.v447140.v804606
