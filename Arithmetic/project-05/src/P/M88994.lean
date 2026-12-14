import P.M67267

namespace w439130.v861911.w428741

namespace w675165

theorem w980296 (r n : ℕ) (hn : 1 ≤ n) :
    w036954 r n + 1 ≤ (r + 1) * n * (w177551 r n + 1) := by
  have hk : 1 ≤ (r + 1) * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
  unfold w036954
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem w178339 (r n : ℕ) (hn : 1 ≤ n) :
    (w036954 r n + 1) ^ r ≤ w177551 r n * (w177551 r n + 1) ^ r := by
  calc (w036954 r n + 1) ^ r ≤ ((r + 1) * n * (w177551 r n + 1)) ^ r :=
        Nat.pow_le_pow_left (w980296 r n hn) r
    _ = w177551 r n * (w177551 r n + 1) ^ r := by rw [mul_pow]; rfl

end w675165

theorem w579739 : w675165 := by
  intro r n hn
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc (w036954 r n + 1) ^ r ≤ w177551 r n * (w177551 r n + 1) ^ r :=
        w675165.w178339 r n hn
    _ < (w177551 r n + 1) * (w177551 r n + 1) ^ r :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (Nat.succ_pos _) r)
    _ = (w177551 r n + 1) ^ r * (w177551 r n + 1) := Nat.mul_comm _ _

end w439130.v861911.w428741
