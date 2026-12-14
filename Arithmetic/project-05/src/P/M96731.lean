module
public import P.M24121

@[expose] public section

namespace w387988

open w351061 Real WeierstrassCurve

private theorem w846664 (A B : ℤ) : 0 < w444119 A B :=
  Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))

private theorem w571956 (A B : ℤ) :
    Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) ≤ w444119 A B := by
  unfold w444119
  apply Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hA : |(A : ℝ)| ≤ |(A : ℝ)| ^ 3 := by
    rcases eq_or_ne A 0 with rfl | hA
    · simp
    · have h1 : (1 : ℝ) ≤ |(A : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hA
      have h2 : (1 : ℝ) ≤ |(A : ℝ)| ^ 2 := one_le_pow₀ h1
      nlinarith [abs_nonneg (A : ℝ)]
  have hB : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
    rcases eq_or_ne B 0 with rfl | hB
    · simp
    · have h1 : (1 : ℝ) ≤ |(B : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hB
      rw [← sq_abs]
      nlinarith
  exact max_le_max (max_le_max hA hB) le_rfl

private theorem w897577 {q : ℚ} {m : ℤ} (h : q ^ 2 = m) :
    ∃ k : ℤ, q = k := by
  have hden : q.den ^ 2 = 1 := by
    rw [← Rat.den_pow, h]
    simp
  have h1 : q.den = 1 := by
    simpa using hden
  exact ⟨q.num, ((Rat.den_eq_one_iff q).1 h1).symm⟩

private theorem w635766 {A B : ℤ} {x y : ℚ}
    (h : (w923474 A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h' := (Affine.equation_iff x y).1 h.1
  simpa [w923474] using h'

private theorem w781796 {A B X : ℤ} {y : ℚ}
    (h : (w923474 A B).toAffine.Nonsingular (X : ℚ) y) :
    (Affine.Point.some (X : ℚ) y h : w131508 A B).naiveHeight =
      Real.log (max |(X : ℝ)| 1) := by
  rw [Affine.Point.naiveHeight_eq_logHeight₁]
  simp [Affine.Point.xRep, Rat.logHeight₁_eq_log_max]

private theorem w020366 {c : ℕ} {C : ℝ} (hc : w157527 c)
    (hC : w428677 C) {A B : ℤ} (hD : w160820 A B ≠ 0) (Q : w131508 A B)
    (hQ : w896388 Q) :
    w633609 Q ≤ ((c : ℝ) + C) * w444119 A B := by
  have w337904 := (abs_le.1 (hC A B hD Q)).2
  have w678605 : Q.naiveHeight ≤ (c : ℝ) * w444119 A B := by
    cases Q with
    | zero => exact hQ.elim
    | some x y h =>
      obtain ⟨X, rfl⟩ := hQ
      obtain ⟨Y, rfl⟩ := w897577 (m := X ^ 3 + A * X + B)
        (by rw [w635766 h]; push_cast; ring)
      have hYX : Y ^ 2 = X ^ 3 + A * X + B := by exact_mod_cast w635766 h
      rw [w781796]
      have hL := hc A B X Y hD hYX _ (le_max_left _ _) (le_max_right _ _)
      calc Real.log (max |(X : ℝ)| 1) ≤ c * Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) := hL
        _ ≤ (c : ℝ) * w444119 A B :=
          mul_le_mul_of_nonneg_left (w571956 A B) (Nat.cast_nonneg _)
  linarith

theorem w947342 : w499345 := by
  intro c D hH w691566 w634877 hHL A B hD hR P hP n hn
  obtain ⟨hc, w860387⟩ := w634877
  have w348293 : (0 : ℝ) < D := one_div_pos.mp hc
  have w513829 := w846664 A B
  have h1 := w860387 A B hD hR P hP
  have h2 := hH.2.1 A B hD P n
  have h3 := w020366 hHL w691566 hD (n • P) hn
  have h4 : ((n : ℝ) ^ 2 * (1 / (D : ℝ))) * w444119 A B ≤
      ((c : ℝ) + w004530) * w444119 A B :=
    calc ((n : ℝ) ^ 2 * (1 / (D : ℝ))) * w444119 A B
        = (n : ℝ) ^ 2 * (1 / (D : ℝ) * w444119 A B) := by ring
      _ ≤ (n : ℝ) ^ 2 * w633609 P := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = w633609 (n • P) := h2.symm
      _ ≤ ((c : ℝ) + w004530) * w444119 A B := h3
  have h5 : (n : ℝ) ^ 2 ≤ ((c : ℝ) + w004530) * D := by
    have w911673 := le_of_mul_le_mul_right h4 w513829
    rwa [← div_eq_mul_one_div, div_le_iff₀ w348293] at w911673
  have h7 : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_le_self_sq n
  have w754179 : (n.natAbs : ℝ) ≤ (((c + w004530) * D : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast w754179

end w387988
