import P.M23956

noncomputable section
namespace w403962
open w357961 w357961.w075803 w357961.w075803.w700974

def w652722 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w453574 d n),
  ((w682037 W.w156421 W.scale : ℕ) : ℝ) ^ 2 / 3 ≤ w927159 W.scale W.w847019 ∧
  w927159 W.scale W.w847019 ≤ w560388.w262536 (v066965 W.scale) W.w847019 ∧
  w560388.w262536 (v066965 W.scale) W.w847019 ≤ (1 + 3 / W.w954426 ^ 2) * w927159 W.scale W.w847019 ∧
  w560388.w262536 (v066965 W.scale) W.w847019 ≤
    2 / 5 * ((w682037 W.w156421 W.scale : ℕ) : ℝ) ^ 2

private theorem w696995 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1 / 400) :
    (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  nlinarith [mul_nonneg h₀ h₀, mul_nonneg (mul_nonneg h₀ h₀) h₀]

theorem w414353 : w652722 := by
  intro A d n W
  have ht : (20 : ℝ) ≤ W.w954426 := by
    have := W.w865349.w959163.2.1
    exact le_of_add_le_of_nonneg_right this (by positivity)
  have hb : W.w156421 ≠ 0 := by have := W.w865349.w376248; omega
  set t := W.w954426
  set L := t ^ W.w156421
  set η := v066965 W.scale
  set lam := ((w682037 W.w156421 W.scale : ℕ) : ℝ)
  have hη : η = (t ^ 2)⁻¹ := inv_pow _ _
  have w604525 : 0 < η := by rw [hη]; positivity
  have hη₁ : η ≤ 1 / 400 := by
    rw [hη, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have hL : 20 ≤ L := ht.trans (le_self_pow₀ (by linarith) hb)
  have hs := w608784 (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    w604525 (by linarith) (by linarith)
  have hmem := w193655 (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    w604525 (by linarith) (by linarith)
  have hX := w560388.w480668.w365669 (Λ := W.w847019) w604525 (by linarith)
    fun l hl => by linarith [(hmem l hl).1]
  change |w927159 W.scale W.w847019 - _| ≤ _ at hs
  change w927159 W.scale W.w847019 ≤ _ ∧ _ ≤ (1 + η) ^ 2 * w927159 W.scale W.w847019 at hX
  set K := w927159 W.scale W.w847019
  set X := w560388.w262536 η W.w847019
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  have w069379 : L ≤ lam := w894491
  have w674931 : lam < L + 1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ L by linarith)
  have w794970 : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have hK : lam ^ 2 / 3 ≤ K := by nlinarith
  have hK₀ : 0 ≤ K := (by positivity : 0 ≤ lam ^ 2 / 3).trans hK
  have hsq : (1 + η) ^ 2 ≤ 1 + 3 / t ^ 2 := by rw [div_eq_mul_inv, ← hη]; nlinarith
  refine ⟨hK, hX.1, hX.2.trans (mul_le_mul_of_nonneg_right hsq hK₀), hX.2.trans ?_⟩
  have w231612 : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  calc (1 + η) ^ 2 * K ≤ (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left w231612 (sq_nonneg _)
    _ ≤ 2 / 5 * L ^ 2 :=
        mul_le_mul_of_nonneg_right (w696995 w604525.le hη₁) (sq_nonneg _)
    _ ≤ 2 / 5 * lam ^ 2 := by gcongr

end w403962
