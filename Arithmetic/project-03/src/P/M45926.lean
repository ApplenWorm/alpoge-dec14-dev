module
public import P.M50044
public import P.M52458

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

theorem w064290 : w119517 := by
  classical
  intro F _ _ σ α
  set x : Fin 2 → F := Fin.cons 1 ![α] with hx
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : 1 ≤ w126728 x := w492978 x 0 (by simp [x])
  have hE : Real.exp ((Module.finrank ℚ F : ℝ) * w819823 ![α]) = w126728 x := by
    unfold w819823 v818239
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log (by linarith)]
  rw [hE]
  have hI : ∀ w : InfinitePlace F, 1 ≤ w467041 w x := fun w => by
    unfold w467041
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
  have hF : ∀ v : FinitePlace F, 1 ≤ w369295 v x := fun v => by
    unfold w369295
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) 0 (by simp [x])
  set w := InfinitePlace.mk σ
  have hw : max 1 ‖σ α‖ ≤ w467041 w x := by
    unfold w467041
    refine max_le ?_ ?_
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 1
        (by simp [x, w, InfinitePlace.apply])
  have w462571 : w467041 w x ≤ w467041 w x ^ w.mult :=
    le_self_pow₀ (hI w) InfinitePlace.mult_ne_zero
  have w220781 : 1 ≤ ∏ w' ∈ Finset.univ.erase w, w467041 w' x ^ w'.mult :=
    Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w')
  have w728137 : w467041 w x ^ w.mult ≤ ∏ w' : InfinitePlace F, w467041 w' x ^ w'.mult := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    exact le_mul_of_one_le_right (zero_le_one.trans ((hI w).trans w462571)) w220781
  have hfin : 1 ≤ ∏ᶠ v : FinitePlace F, w369295 v x := one_le_finprod hF
  unfold w126728
  calc max 1 ‖σ α‖ ≤ ∏ w' : InfinitePlace F, w467041 w' x ^ w'.mult := hw.trans (w462571.trans w728137)
    _ ≤ _ := le_mul_of_one_le_right
        (zero_le_one.trans (Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w'))) hfin

end w439130.v447140.v804606
