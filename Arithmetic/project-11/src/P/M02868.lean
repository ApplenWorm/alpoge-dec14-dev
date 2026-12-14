import P.M80614

section

noncomputable section

namespace w403962.w278415


private theorem w262707 {d : ℕ} (κ : ℕ) (hd : 1 ≤ d) : κ < w439130.v896959.w354531 d κ (d + 1) :=
  Nat.lt_of_lt_of_le κ.lt_succ_self (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))

private theorem w577514 (d r s l m κ : ℕ) :
    w439130.v896959.w500368 d r s l m κ =
      d * (100 * (r ^ 4 * (w439130.v896959.w355979 m * (l + s + 1))) + 100 * (r ^ 4 * w439130.v896959.w354531 d κ (d +
          1))) := by
  rw [w439130.v896959.w500368]; ring

private theorem w937738 (r s l m : ℕ) :
    w420626 r s l m ≤ 36 * (r ^ 4 * (w439130.v896959.w355979 m * (l + s + 1))) :=
  calc w420626 r s l m = 36 * (r ^ 4 * (w439130.v896959.w355979 m * (l + s))) :=
      by rw [w420626]; ring
    _ ≤ 36 * (r ^ 4 * (w439130.v896959.w355979 m * (l + s + 1))) := by gcongr 36 * (_ * (_ * ?_)); omega

theorem w673071 (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    r ^ 2 < w439130.v896959.w500368 d r s l m κ ∧ κ < w439130.v896959.w500368 d r s l m κ ∧ w420626 r s l m ≤
        w439130.v896959.w500368 d r s l m κ := by
  have hG := w262707 κ hd
  have w367731 : r ^ 2 ≤ r ^ 4 * w439130.v896959.w354531 d κ (d + 1) :=
    (Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hκ : κ < r ^ 4 * w439130.v896959.w354531 d κ (d + 1) :=
    hG.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hA := w577514 d r s l m κ ▸ Nat.le_mul_of_pos_left
    (100 * (r ^ 4 * (w439130.v896959.w355979 m * (l + s + 1))) + 100 * (r ^ 4 * w439130.v896959.w354531 d κ (d + 1)))
        hd
  have hK := w937738 r s l m
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem w947705 (d r s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : δ ≤ κ) :
    d * (w420626 r s l m + 2 * w685544 r s l m + (r + 1) * δ) ≤ w439130.v896959.w500368 d r s l m
        κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hF : w685544 r s l m ≤ r ^ 4 * (w439130.v896959.w355979 m * (l + s + 1)) :=
    calc w685544 r s l m ≤ w439130.v896959.w355979 m * (r * (l + s + 1)) := by
          rw [w685544]; gcongr
          exact (Nat.sub_le _ _).trans (by gcongr <;> omega)
      _ = r * (w439130.v896959.w355979 m * (l + s + 1)) := by ring
      _ ≤ r ^ 4 * (w439130.v896959.w355979 m * (l + s + 1)) := by gcongr
  have w037486 : (r + 1) * δ ≤ 2 * (r ^ 4 * w439130.v896959.w354531 d κ (d + 1)) :=
    calc (r + 1) * δ ≤ (2 * r ^ 4) * w439130.v896959.w354531 d κ (d + 1) :=
          Nat.mul_le_mul (by omega) (hδ.trans (w262707 κ hd).le)
      _ = 2 * (r ^ 4 * w439130.v896959.w354531 d κ (d + 1)) := by ring
  have hK := w937738 r s l m
  rw [w577514, show ∀ x y : ℕ, d * (100 * x + 100 * y) = 2 * (d * (50 * x + 50 * y)) by
    intros; ring, Nat.mul_div_cancel_left _ two_pos]
  exact Nat.mul_le_mul_left _ (by omega)

theorem w389918 (d r s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (w420626 r s l m + w439130.v896959.w355979 m * (l - (2 * s + 1))) ≤ w439130.v896959.w500368 d r s l m
        κ := by
  have hT : w439130.v896959.w355979 m * (l - (2 * s + 1)) ≤ r ^ 4 * (w439130.v896959.w355979 m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hK := w937738 r s l m
  rw [w577514]
  exact Nat.mul_le_mul_left _ (by omega)

end w403962.w278415
