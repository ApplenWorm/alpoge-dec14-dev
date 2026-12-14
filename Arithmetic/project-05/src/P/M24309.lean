module
public import P.M29757

public section

namespace w387988

open w351061

private theorem w947904 (hR : w443720) {p t m : ℕ} (hp : p.Prime)
    (hm : 0 < m) : w856042 (p ^ t * m) ≤ p * m := by
  obtain ⟨hmul, w462571, hle, -⟩ := hR
  refine (hmul _ _).trans (Nat.mul_le_mul ?_ (hle m hm))
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [pow_zero]
    exact (hle 1 one_pos).trans hp.one_le
  · rw [w462571 p t ht]
    exact hle p hp.pos

theorem w538347 : w237056 := by
  intro hR ε K hε hK v w t p w573381 hw hvw hp w683248
  obtain ⟨m, rfl⟩ := w683248
  have hm : 0 < m := Nat.pos_of_mul_pos_left hw
  have habc := hK v (p ^ t * m) (v + p ^ t * m) w573381 hw hvw rfl
  have w062432 : w856042 (v * (p ^ t * m) * (v + p ^ t * m)) ≤ w856042 (v * (v + p ^ t * m)) * (p * m) :=
    calc w856042 (v * (p ^ t * m) * (v + p ^ t * m))
        = w856042 (v * (v + p ^ t * m) * (p ^ t * m)) := by rw [mul_right_comm]
      _ ≤ w856042 (v * (v + p ^ t * m)) * w856042 (p ^ t * m) := hR.1 _ _
      _ ≤ w856042 (v * (v + p ^ t * m)) * (p * m) :=
        Nat.mul_le_mul_left _ (w947904 hR hp hm)
  have w167635 : (p : ℝ) ^ t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  have w157548 : ((p ^ t * m : ℕ) : ℝ) / (p : ℝ) ^ t = m := by
    push_cast
    field_simp
  have hK0 : 0 ≤ K := by
    by_contra h
    have hneg : K * (w856042 (v * (p ^ t * m) * (v + p ^ t * m)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hpos : (0 : ℝ) < ((v + p ^ t * m : ℕ) : ℝ) := by positivity
    linarith
  rw [w157548]
  refine habc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)) hK0)
  exact (Nat.cast_le.2 w062432).trans_eq (by push_cast; ring)

end w387988
