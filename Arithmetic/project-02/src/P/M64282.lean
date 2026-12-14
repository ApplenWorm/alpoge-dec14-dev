module
public import P.M26075

public section

namespace w439130.w777336.w007911
open w351061

theorem w585629 : ∀ (h y : ℕ), y ≤ w719260 h y
  | 0, _ => le_rfl
  | h + 1, y => (w585629 h y).trans Nat.lt_two_pow_self.le

theorem w124848 : ∀ (h : ℕ) {y z : ℕ}, y ≤ z → w719260 h y ≤ w719260 h z
  | 0, _, _, hyz => hyz
  | h + 1, _, _, hyz => Nat.pow_le_pow_right (by norm_num) (w124848 h hyz)

theorem w103958 : ∀ (h y : ℕ), w719260 h y < w719260 h (y + 1)
  | 0, y => Nat.lt_succ_self y
  | h + 1, y => Nat.pow_lt_pow_right (by norm_num) (w103958 h y)

theorem w403969 (k y : ℕ) : ∀ h, w719260 h (w719260 k y) = w719260 (h + k) y
  | 0 => by rw [Nat.zero_add]; rfl
  | h + 1 => by
    rw [Nat.add_right_comm h 1 k]
    exact congrArg (2 ^ ·) (w403969 k y h)

theorem w216687 (h y : ℕ) : 2 * w719260 (h + 1) y ≤ w719260 (h + 1) (y + 1) := by
  change 2 * 2 ^ w719260 h y ≤ 2 ^ w719260 h (y + 1)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (w103958 h y)

theorem w432947 (h y : ℕ) : w719260 (h + 2) y * w719260 (h + 2) y ≤ w719260 (h + 2) (y + 1) := by
  change 2 ^ w719260 (h + 1) y * 2 ^ w719260 (h + 1) y ≤ 2 ^ w719260 (h + 1) (y + 1)
  rw [← pow_add, ← two_mul]
  exact Nat.pow_le_pow_right (by norm_num) (w216687 h y)

variable {h h' y y' z a b n : ℕ}

theorem w768498 (hn : n ≤ y) : n ≤ w719260 h y := hn.trans (w585629 h y)

theorem w665203 (ha : a ≤ w719260 h y) (hh : h ≤ h') (hyz : y ≤ z) : a ≤ w719260 h' z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  refine (ha.trans (w124848 h hyz)).trans ?_
  rw [Nat.add_comm, ← w403969]
  exact w585629 k _

theorem w676935 (ha : a ≤ w719260 h y) (hyz : y + 1 ≤ z) : a + 1 ≤ w719260 h z :=
  (Nat.succ_le_of_lt (lt_of_le_of_lt ha (w103958 h y))).trans (w124848 h hyz)

theorem w518564 (ha : a ≤ w719260 (h + 1) y) (hb : b ≤ w719260 (h + 1) y') (hyz : y + 1 ≤ z)
    (w374205 : y' + 1 ≤ z) : a + b ≤ w719260 (h + 1) z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  have ha' := ha.trans (w124848 (h + 1) (show y ≤ w by omega))
  have hb' := hb.trans (w124848 (h + 1) (show y' ≤ w by omega))
  have := w216687 h w
  omega

theorem w383766 (ha : a ≤ w719260 (h + 2) y) (hb : b ≤ w719260 (h + 2) y') (hyz : y + 1 ≤ z)
    (w374205 : y' + 1 ≤ z) : a * b ≤ w719260 (h + 2) z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  exact (Nat.mul_le_mul (ha.trans (w124848 (h + 2) (show y ≤ w by omega)))
    (hb.trans (w124848 (h + 2) (show y' ≤ w by omega)))).trans (w432947 h w)

theorem w738383 (ha : a ≤ w719260 h y) : 2 ^ a ≤ w719260 (h + 1) y :=
  Nat.pow_le_pow_right (by norm_num) ha

end w439130.w777336.w007911
