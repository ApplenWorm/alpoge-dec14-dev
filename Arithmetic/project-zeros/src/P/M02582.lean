module
public import P.M04957

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field.v690086.w564933
open w357961 w080701 w883580.Field

theorem w190330 {O : Type} [CommRing O] {D : Type} [Fintype D] {w255117 v' q : ℕ} [NeZero w255117] [NeZero v']
    [NeZero q] (hq : q = w255117 * v') (b : Module.Basis D ℤ O) (x : w778835 D q) :
    w136914 b x = w136914 b (w035907 w255117 x) + (w255117 : O) * w136914 b (w625435 w255117 v' x) := by
  classical
  simp only [w136914, w035907, w625435, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hlt : (x c).val / w255117 < v' := by
    have h1 : (x c).val < w255117 * v' := lt_of_lt_of_eq (ZMod.val_lt (x c)) hq
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_neZero w255117)]
    exact lt_of_lt_of_eq h1 (mul_comm _ _)
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hn : (((x c).val : ℕ) : O) = (((x c).val % w255117 : ℕ) : O) + (w255117 : O) * (((x c).val / w255117 : ℕ) : O) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  simp only [zsmul_eq_mul, Int.cast_natCast]
  rw [hn]
  ring

end w883580.Field.v690086.w564933
