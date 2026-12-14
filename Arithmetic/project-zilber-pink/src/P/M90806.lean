import P.M12143
import P.M90223

set_option autoImplicit false
namespace w399838.J
open w581521
variable {F : Sc} {D : w063846} {R : ℕ}
def w325207 (F : Sc) : Prop := ∀ R, A 9 R ≤ F R
theorem w595379 (g : w265480 F) : w325207 F := g.le
theorem w979908 : K.w316072 ℂ := K.P.w455305 ℂ
theorem w050950 : K.w316072 ℝ := K.P.w455305 ℝ
theorem w085608 (g : w886645 F) {k : ℕ} (R : ℕ) (h : k ≤ 13 := by decide) : ack k R ≤ F R := (ack_mono_left R h).trans (g.w085608 R)
theorem w099830 (g : w265480 F) (s : w224615 D R) (j : ℕ) : w224615 D (F^[j] R) := w788870 s (w844177 g j.zero_le R)
theorem w448814 (F : Sc) (R : ℕ) : w733626 F R = F (F^[98] R) := Function.iterate_succ_apply' F 98 R
theorem w349855 (F : Sc) (R : ℕ) : w733626 F R = F (F (F^[97] R)) := (w448814 F R).trans (congrArg F (Function.iterate_succ_apply' F 97 R))
theorem w877806 (F : Sc) (R : ℕ) : w733626 F R = F (F (F (F^[96] R))) := (w349855 F R).trans (congrArg (F <| F ·) (Function.iterate_succ_apply' F 96 R))
theorem w043570 (b : w524132 R) : v080436 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) b⟩
theorem w915083 (g : w265480 F) (R : ℕ) : R + 2 ≤ F R :=
  (show R + 2 ≤ A 1 R from le_trans (by omega) (add_lt_ack 6 R).le).trans ((w693945.w743159 (by decide)).trans (g.le R))
theorem w894974 (g : w265480 F) {j : ℕ} (h : j ≤ 882 := by decide) : A j (F R) ≤ w733626 F R := w693945.w620359 g h
end w399838.J
