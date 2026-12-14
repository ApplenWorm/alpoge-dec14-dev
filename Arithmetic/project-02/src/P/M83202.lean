import P.M90145
import P.M26741
import P.M41414
import P.M46991

namespace w439130.Flat.One
open E.w980052 w439130.w906888.v033979 w000119 w000119.v692232
open v599322 (w650241)
open v298554 (w180281)

def w299161 (t : ℕ) : ℕ :=
  w965443 (w315540 (order (t + 1)) (7 * v655071 (t + 1))) (v838020 (t + 1)) + w070576 t

theorem w015160 (coeff : w874900) {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    w397788 (order (t + 1)) ≤ 2 ^ (3 * l + 83) ∧ w098372 0 (36 * l + 754) 10 (w299161 t) := by
  have w410163 : w697493 3 = 61 := rfl
  have el : w246861 61 3 (t + 1) = l := by rw [w246861, ← hl]; ring
  have hr₂ : 2 * w265872 3 (t + 1) ≤ l := by rw [w265872]; omega
  have hy : 20 ≤ l := by omega
  have D : w098372 0 (36 * l + 754) 0 (w070576 t) :=
    w397003 ((coeff t).trans (Nat.pow_le_pow_right two_pos (show _ ≤ 36 * l + 754 by omega)))
  rw [w299161, w965443, v655071, v838020, order, v563674, w484530, w410163, el]
  clear hl el
  generalize w265872 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @w049637 0 l hy
  have n₁ := @w049637 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, w098372 0 l c x → c ≤ 60 → w098372 0 (2 * l + 60) 0 x := fun h hc => w650241 h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : w098372 0 l 0 l := w397003 Nat.lt_two_pow_self.le
  have R : w098372 0 l 0 r := L.v558824 hr
  have m0 : 2 * w671148 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [w671148, w030278, pow_succ]
    omega
  have M : w098372 0 l 11 (w671148 3 l + 1) := (w397003 (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * w671148 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : w098372 0 (2 * l + 60) 0 (w634447 3 l) := w650241 (w180281
    ((((n₀ 2).mul (T.mul (L.add (n₀ (w606390 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30) (by decide)) S)
    (by omega)
  have C : w098372 0 l 22 (w839360 61 l (w671148 3 l)) := (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : w098372 0 (2 * l + 60) 20 (w485973 (20 * r ^ 2 * w839360 61 l (w671148 3 l) + w634447 3 l)) :=
    ((n₁ 1000).mul (((up (((n₀ 20).mul (R.pow 2)).mul C) (by decide)).add κ).pow 4)).mono (by decide)
  have depth : w671148 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : 7 * max (10 * r ^ 2) (w671148 3 l + 1) ≤ 2 ^ (2 * (l + 9) + 6) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    refine (Nat.mul_le_mul (show 7 ≤ 2 ^ 3 by norm_num) (max_le (by rw [pow_add]; omega) depth)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have B := w650241 (w809170 (x := l + 9) (by omega) (Nat.succ_pos _) depth shape
    ((w650241 Z (by omega)).mono (by decide))) (show _ ≤ 36 * l + 754 by omega)
  have n₂ := @w049637 0 (36 * l + 754) (by omega)
  exact ⟨(w740079 (Nat.succ_pos _) depth).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((((n₂ 100).mul (w650241 Z (by omega))).mul (B.add (n₂ 1))).pow 2).add D).mono (by decide)⟩

theorem w125906 (coeff : w874900)
    (h : w915987 w070576 w299161 fun t => w397788 (order (t + 1))) : w702975 := by
  intro t F _ _ x h₀ h₁
  obtain ⟨e, c⟩ := w015160 coeff (t := t) rfl
  have one : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have w739387 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F :=
    div_nonneg ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm) (Nat.cast_nonneg _)
  have c' : w299161 t ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) := le_trans c (Nat.pow_le_pow_right two_pos
    (Nat.pow_le_pow_right two_pos (show 36 * (1488 * (t + 2)) + 754 + 10 ≤ _ by omega)))
  exact (h t F x h₀ h₁).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (coeff t)) w739387))
    (mul_le_mul (Nat.cast_le.2 c') (pow_le_pow_right₀ one (e.trans (Nat.pow_le_pow_right two_pos (by omega))))
      (pow_nonneg (zero_le_one.trans one) _) (Nat.cast_nonneg _)))

theorem w301214 (h : w702975) : w906888.v992012.w311916 := fun t F _ _ x h₀ h₁ => by
  have le : 2 ^ (2 ^ 13 * (t + 2)) ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (le_trans (by omega) Nat.lt_two_pow_self.le)
  refine (h t F x h₀ h₁).trans ?_
  rw [mul_add, ← add_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (div_nonneg
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm) (Nat.cast_nonneg _)))) le_rfl

end w439130.Flat.One
