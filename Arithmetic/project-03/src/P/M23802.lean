module
public import P.M31977
public import P.M26198

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem w386686 {n : ℕ} (α : Fin n → F) :
    Real.exp ((Module.finrank ℚ F : ℝ) * w819823 α) = w126728 (Fin.cons 1 α : Fin (n + 1) → F) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hR : 0 < w126728 (Fin.cons 1 α : Fin (n + 1) → F) := zero_lt_one.trans_le (w088032 α)
  have hh : (Module.finrank ℚ F : ℝ) * w819823 α = Real.log (w126728 (Fin.cons 1 α : Fin (n + 1) → F)) := by
    rw [w819823, v818239]
    field_simp
  rw [hh, Real.exp_log hR]

theorem w631245 (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (i : Fin n) :
    |σ (α i)| ≤ w126728 (Fin.cons 1 α : Fin (n + 1) → F) := by
  classical
  set x : Fin (n + 1) → F := Fin.cons 1 α with hx
  set w₀ : InfinitePlace F := InfinitePlace.mk (Complex.ofRealHom.comp σ)
  have ha : w₀ (α i) = |σ (α i)| := by
    rw [InfinitePlace.apply]
    simp
  have h1 : w₀ (α i) ≤ w467041 w₀ x := by
    unfold w467041
    exact le_ciSup_of_le (Set.finite_range fun k => w₀ (x k)).bddAbove i.succ
      (by rw [hx, Fin.cons_succ])
  have h2 : w467041 w₀ x ≤ w467041 w₀ x ^ w₀.mult :=
    le_self_pow₀ (w064764 w₀ α) InfinitePlace.mult_ne_zero
  have h3 : w467041 w₀ x ^ w₀.mult ≤ ∏ w : InfinitePlace F, w467041 w x ^ w.mult := by
    rw [← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace F => w467041 w x ^ w.mult)
      (Finset.mem_univ w₀)]
    exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (w064764 w₀ α)) _)
      (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (w064764 w α))
  have h4 : ∏ w : InfinitePlace F, w467041 w x ^ w.mult ≤ w126728 x := by
    unfold w126728
    exact le_mul_of_one_le_right
      (Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (w064764 w α)) _)
      (one_le_finprod fun v => w059262 v α)
  rw [← ha]
  exact h1.trans (h2.trans (h3.trans h4))

theorem w447476 (r : ℝ) : |(round r : ℝ)| ≤ |r| + 1 / 2 := by
  have h1 := abs_sub_abs_le_abs_sub (round r : ℝ) r
  have h2 := abs_sub_round r
  rw [abs_sub_comm] at h1
  linarith

theorem w285247 : w278603 := by
  intro F _ _ n α σ q hq
  have hE : Real.exp ((Module.finrank ℚ F : ℝ) * w819823 α) = w126728 (Fin.cons 1 α : Fin (n + 1) → F) :=
    w386686 α
  have w400209 : 1 ≤ Real.exp ((Module.finrank ℚ F : ℝ) * w819823 α) := by
    rw [hE]; exact w088032 α
  have w094685 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  unfold w646365
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [w607825, Fin.cons_zero]
    nlinarith
  · simp only [w607825, Fin.cons_succ]
    have h1 := w447476 ((q : ℝ) * σ (α i))
    have h2 : |σ (α i)| ≤ Real.exp ((Module.finrank ℚ F : ℝ) * w819823 α) := by
      rw [hE]; exact w631245 σ α i
    rw [abs_mul] at h1
    have h3 : |(q : ℝ)| * |σ (α i)| ≤ |(q : ℝ)| * Real.exp ((Module.finrank ℚ F : ℝ) * w819823 α) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    nlinarith

end w439130.v447140.v804606
