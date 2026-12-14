module
public import P.M24121

@[expose] public section

namespace w387988

open Real WeierstrassCurve

private theorem w125377 (A B : ℤ) : Real.log 2 ≤ w444119 A B :=
  Real.log_le_log (by norm_num) (le_max_right _ _)

private theorem w130868 (S : Finset ℕ) : 0 ≤ ∑ p ∈ S, Real.log p :=
  Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p

private theorem w994351 {c : ℝ}
    (hc : w967369 c) {A B : ℤ} (hd : w160820 A B ≠ 0) (S : Finset ℕ)
    (Q : w131508 A B) (hQ : w329884 S Q) :
    Q.naiveHeight ≤ c * (1 + w444119 A B + ∑ p ∈ S, Real.log p) := by
  cases Q with
  | zero => exact hQ.elim
  | some x y h =>
    have w214820 : y ^ 2 = x ^ 3 + A * x + B := by
      have h1 := (Affine.equation_iff x y).mp h.1
      simpa [w923474] using h1
    rw [Affine.Point.naiveHeight_eq_logHeight₁]
    simpa [Affine.Point.xRep] using hc A B hd S x y w214820 hQ

theorem w708381 : w083405 := by
  intro c D hH w691566 hSup w634877 A B hd hR P hP S n hn
  obtain ⟨hD0, hL⟩ := w634877
  have hD : (0 : ℝ) < D := one_div_pos.mp hD0
  set J := w444119 A B
  set s := ∑ p ∈ S, Real.log p
  have w065034 : Real.log 2 ≤ J := w125377 A B
  have w463900 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have w544984 : (2 : ℝ) / 3 < J := lt_of_lt_of_le w463900 w065034
  have w513829 : 0 < J := by linarith
  have hs : 0 ≤ s := w130868 S
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hX : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have w376869 : ((w004530 : ℕ) : ℝ) = 8 := by norm_num [w004530]
  have w540136 : w633609 (n • P) = (n : ℝ) ^ 2 * w633609 P := hH.2.1 A B hd P n
  have w800715 : 1 / (D : ℝ) * J ≤ w633609 P := hL A B hd hR P hP
  have w337904 : w633609 (n • P) ≤ (n • P).naiveHeight + 8 * J := by
    have := (abs_le.mp (w691566 A B hd (n • P))).2
    rw [w376869] at this
    linarith
  have w678605 := w994351 hSup hd S (n • P) hn
  have h3 : (n : ℝ) ^ 2 * (1 / (D : ℝ) * J) ≤ (n : ℝ) ^ 2 * w633609 P :=
    mul_le_mul_of_nonneg_left w800715 hX
  have w137697 : (n : ℝ) ^ 2 * J ≤ D * (2 * c * (1 + J + s) + 8 * J) := by
    have he : (n : ℝ) ^ 2 * (1 / (D : ℝ) * J) = (n : ℝ) ^ 2 * J / D := by
      field_simp
    rw [he, div_le_iff₀ hD] at h3
    nlinarith
  have w036682 : 2 * c * (1 + J + s) + 8 * J ≤ (7 * c + 8) * (J + s) := by
    nlinarith [mul_nonneg hc hs, mul_le_mul_of_nonneg_left w544984.le hc]
  have hgoal : ((7 * c + 8 : ℝ)) * D * (1 + s / J) = (7 * c + 8) * D * (J + s) / J := by
    field_simp
  push_cast
  rw [w376869, hgoal, le_div_iff₀ w513829]
  nlinarith [mul_le_mul_of_nonneg_left w036682 hD.le]

end w387988
