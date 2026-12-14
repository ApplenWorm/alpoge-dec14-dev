import P.M03766

set_option autoImplicit false
noncomputable section
namespace w299695.P
open w810138 Matrix Complex
open w810138.w468798 (w541248 w612121 sym w074208 w624951)
variable {g M : ℕ} {w w' : w541248 g → ℝ} {f f' : w541248 g → ℂ} {n n' a b c : ℤ} {F F' : w541248 g → w300491 g} {v : w541248 g}

namespace v297605

theorem w164981 (g : ℕ) : 2 * g + 16 ≤ o153732 g := le_trans (by nlinarith) Nat.lt_two_pow_self.le

theorem w458534 (g : ℕ) : (2 : ℝ) * g ≤ o153732 g ∧ (16 : ℝ) ≤ o153732 g := by
  have := w164981 g
  exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩

theorem w755921 (h : w435135 g M) : w731930 2 (g + 8) ≤ M / 2 ∧ o153732 g ^ 16 ≤ M / 2 := by
  have a : w731930 2 (g + 8) ≤ M / 2 := (Nat.le_div_iff_mul_le two_pos).2 (le_trans
    (show 2 ^ (w731930 1 (g + 8) + 1) ≤ _ from Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self) h.1)
  refine ⟨a, le_trans ?_ a⟩
  rw [o153732, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (g + 4 + 4) from (Nat.mul_le_mul_right 16 ?_).trans_eq
    (pow_add 2 _ 4).symm)
  clear a h
  induction g with
  | zero => norm_num
  | succ g ih => rw [add_right_comm, pow_succ 2]; exact le_trans (by ring_nf; omega) (Nat.mul_le_mul_right 2 ih)

theorem w625279 (v : w541248 g) (i j : Fin g) : sym v j i = sym v i j := by
  rcases lt_trichotomy i j with h | rfl | h
  exacts [by simp [sym, h.le, h.not_ge], rfl, by simp [sym, h.le, h.not_ge]]

def w574846 : w541248 g →ₗ[ℂ] w300491 g where
  toFun := sym
  map_add' x y := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' z x := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl

theorem w490171 (w573381 : v ∈ w583508 g) (i : Fin g) : 0 < w580876 v i i ∧ 1 ≤ (o153732 g : ℝ) ^ (2 : ℤ) * w580876 v i i ^ 2 := by
  have h := w573381.1 i
  refine ⟨(mul_pos_iff_of_pos_left (by linarith [(w458534 g).2])).1 (zero_lt_one.trans h), ?_⟩
  rw [zpow_ofNat, ← mul_pow]
  exact one_le_pow₀ h.le

end v297605
end w299695.P
