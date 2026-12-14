module
public import P.M66576
import P.M64282

public section

namespace w439130.w197636.w887888
open w351061 w439130.w777336 w439130.w777336.w007911

private theorem w452645 (g r κ : ℕ) (hκ : κ ≤ g) :
    10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 + 5 ≤ 10 ^ 27 * (g + r + 1) ^ 4 := by
  have w495827 : κ * r ≤ g * r := Nat.mul_le_mul_right r hκ
  have h1 : 4 * (g + 1) ^ 2 + κ * r + 1 ≤ 9 * (g + r + 1) ^ 2 := by nlinarith
  have h2 : (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 ≤ 81 * (g + r + 1) ^ 4 :=
    calc _ ≤ (9 * (g + r + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 81 * (g + r + 1) ^ 4 := by ring
  have h3 : 1 ≤ (g + r + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  generalize (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = u at h2 ⊢
  generalize (g + r + 1) ^ 4 = s at h2 h3 ⊢
  omega

private theorem w840990 (g κ r : ℕ) :
    3 * (g + 2) ^ 3 ≤ 10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 := by
  have h1 : (g + 1) ^ 2 ≤ 4 * (g + 1) ^ 2 + κ * r + 1 := by omega
  have h2 : ((g + 1) ^ 2) ^ 2 ≤ (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (g + 2) ^ 3 ≤ 8 * ((g + 1) ^ 2) ^ 2 := by
    have h4 : (g + 2) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h5 : (g + 1) ^ 3 ≤ ((g + 1) ^ 2) ^ 2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    calc (g + 2) ^ 3 ≤ (2 * (g + 1)) ^ 3 := h4
      _ = 8 * (g + 1) ^ 3 := by ring
      _ ≤ 8 * ((g + 1) ^ 2) ^ 2 := Nat.mul_le_mul_left 8 h5
  generalize (g + 2) ^ 3 = a at h3 ⊢
  generalize ((g + 1) ^ 2) ^ 2 = b at h2 h3
  generalize (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = c at h2 ⊢
  omega

theorem v159485 {g a κ r : ℕ} (ha : a ≤ g) (hκ : κ ≤ g) :
    κ * w502590 (4 * (g + 1) ^ 2 + κ * r) + (g * w346458 g + (a + 1) * (g * w346458 g)) +
      w346458 g ≤ w452489 (g + r) := by
  have hY := w452645 g r κ hκ
  have hG := w840990 g κ r
  generalize hy : 10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = y at hY hG
  have hB : w502590 (4 * (g + 1) ^ 2 + κ * r) ≤ w719260 8 y := by rw [← hy]; exact le_rfl
  have hgy : g + 2 ≤ y := by
    have : g + 2 ≤ 3 * (g + 2) ^ 3 := by nlinarith [Nat.one_le_pow 2 (g + 2) (by omega)]
    omega
  have hS : w346458 g ≤ w719260 8 y :=
    w665203 (w738383 (w585629 0 _)) (by norm_num) hG
  have w928099 : κ ≤ w719260 8 y := w768498 (by omega)
  have w172722 : g ≤ w719260 8 y := w768498 (by omega)
  have hay : a + 1 ≤ w719260 8 y := w768498 (by omega)
  have t1 : κ * w502590 (4 * (g + 1) ^ 2 + κ * r) ≤ w719260 8 (y + 1) :=
    w383766 (h := 6) w928099 hB (by omega) (by omega)
  have w014643 : g * w346458 g ≤ w719260 8 (y + 1) :=
    w383766 (h := 6) w172722 hS (by omega) (by omega)
  have t2 : (a + 1) * (g * w346458 g) ≤ w719260 8 (y + 2) :=
    w383766 (h := 6) hay w014643 (by omega) (by omega)
  have w823203 := w518564 (h := 7) w014643 t2 (z := y + 3) (by omega) (by omega)
  have w748634 := w518564 (h := 7) t1 w823203 (z := y + 4) (by omega) (by omega)
  have w874698 := w518564 (h := 7) w748634 hS (z := y + 5) (by omega) (by omega)
  exact w874698.trans (w124848 8 hY)

theorem w698628 {g κ r : ℕ} (hκ : κ ≤ g) :
    w502590 (4 * (g + 1) ^ 2 + κ * r) ≤ w452489 (g + r) :=
  w124848 8 ((Nat.le_add_right _ 5).trans (w452645 g r κ hκ))

theorem w374287 {g a κ : ℕ} (ha : a ≤ g) (hκ : κ ≤ g) :
    κ * w502590 (4 * (g + 1) ^ 2) + (g * w346458 g + (a + 1) * (g * w346458 g)) ≤
      w452489 g := by
  have h := v159485 (r := 0) ha hκ
  simp only [Nat.mul_zero, Nat.add_zero] at h
  exact (Nat.le_add_right _ _).trans h

theorem w684942 (g : ℕ) : w502590 (4 * (g + 1) ^ 2) ≤ w452489 g := by
  have h := w698628 (g := g) (κ := 0) (r := 0) (Nat.zero_le g)
  simp only [Nat.mul_zero, Nat.add_zero] at h
  exact h

theorem w247243 (g : ℕ) : w719260 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ w452489 g := by
  refine w665203 le_rfl (by norm_num) ?_
  have h1 : (g + 1) ^ 2 ≤ (g + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize (g + 1) ^ 2 = u at h1 h2 ⊢
  generalize (g + 1) ^ 4 = s at h1 ⊢
  omega

theorem w223991 {g g' : ℕ} (h : g ≤ g') : w452489 g ≤ w452489 g' :=
  w124848 8 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))

end w439130.w197636.w887888
