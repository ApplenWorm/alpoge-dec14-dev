import P.M40062

namespace w439130.w906888
open NumberField Polynomial w357961 w439130.D v896959

private theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ w351061.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w299090 : w549557 := by
  intro B hT hD w941219 δ K _ _ i G H w795580 w539582 hH P hP j
  obtain ⟨h0, hmono, w112245, habs, hmul⟩ := hT K
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = ∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = (δ + 2) ^ 216 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = (δ + 2) ^ 6 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = q * (S + 1) := ⟨_, rfl⟩
  have w829438 : w975576 B δ = 4 * C := by
    simp only [w975576]
    rw [← hS, ← hq, hC, mul_assoc]
  have hpq : p ≤ q := by rw [hp, hq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have w094685 : 1 ≤ q := by rw [hq]; exact Nat.one_le_pow _ _ (by omega)
  have w821773 : 1 ≤ C := by rw [hC]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hpS : p * S ≤ C := by rw [hC]; exact Nat.mul_le_mul hpq (Nat.le_succ S)
  have hx : (1 : ℝ) ≤ (δ : ℝ) + 2 := by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]
  have w456038 : ((δ : ℝ) + 2) ^ 6 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have w475049 : ((δ : ℝ) + 2) ^ 210 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have w303567 : (1 : ℝ) ≤ ((δ : ℝ) + 2) ^ 6 := one_le_pow₀ hx
  have w824431 : ((δ : ℝ) + 2) ^ 6 * ((δ : ℝ) + 2) ^ 210 = ((δ : ℝ) + 2) ^ 216 := by rw [← pow_add]
  have w353047 : (q : ℝ) = ((δ : ℝ) + 2) ^ 216 := by rw [hq, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  have w629055 : (p : ℝ) = ((δ : ℝ) + 2) ^ 6 := by rw [hp, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  obtain ⟨N, hN, G', α, β, lam, w270241, w954294, w557215⟩ := hD δ K i G H w795580 w539582 hH
  have w167635 := w557215 P hP j
  rw [w829438]
  generalize ((δ : ℝ) + 2) ^ 6 = a at *
  generalize ((δ : ℝ) + 2) ^ 210 = c at *
  generalize ((δ : ℝ) + 2) ^ 216 = e at *
  clear hp hq
  have w152520 : 0 ≤ H := (w552000 _).trans (hH 0)
  have hL : 0 ≤ Real.log (Module.finrank ℚ K) := Real.log_natCast_nonneg _
  have hE : 0 ≤ w697787 K := add_nonneg (by linarith) (by linarith)
  have hCE : (C : ℝ) * w697787 K ≤ v088870 C K := by simpa [w697787] using habs C 1 w821773
  have w039145 : (C : ℝ) ≤ v088870 C K := w112245 C
  have h4 : (4 : ℝ) * v088870 C K ≤ v088870 (4 * C) K := by exact_mod_cast hmul C 4
  have w885339 : ((4 * C : ℕ) : ℝ) = 4 * (C : ℝ) := by push_cast; ring
  rw [w885339]
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have w784561 : (C : ℝ) = e * (S + 1) := by rw [hC, ← w353047]; push_cast; ring
  have he1 : (1 : ℝ) ≤ e := by rw [← w353047]; exact_mod_cast w094685
  have heC : e ≤ C := by rw [w784561]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have w618489 : (C : ℝ) * H ≤ 4 * C * H := by
    have : 0 ≤ (C : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) w152520
    linarith
  rcases w167635 with w740289 | ⟨s, t, hst, w462405⟩
  · have a1 : c * H ≤ C * H := mul_le_mul_of_nonneg_right (w475049.trans heC) w152520
    have a2 : c * w697787 K ≤ C * w697787 K := mul_le_mul_of_nonneg_right (w475049.trans heC) hE
    have a3 : c * (H + w697787 K) = c * H + c * w697787 K := by ring
    linarith
  have w654578 := w941219 (28 * δ ^ 9) N K G' α β lam w270241 s t hst
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = B (28 * δ ^ 9) N := ⟨_, rfl⟩
  rw [← hb] at w654578
  have w418262 : b ≤ S := by
    rw [hb, hS]
    exact Finset.single_le_sum (f := fun N => B (28 * δ ^ 9) N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have w438847 : (b : ℝ) ≤ S := by exact_mod_cast w418262
  have w055743 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have he0 : (0 : ℝ) ≤ e := by linarith
  have w702439 : (b : ℝ) * w255201 G' α β lam ≤ b * (c * (H + w697787 K)) := mul_le_mul_of_nonneg_left w954294 w055743
  have hP1 : a * (H + 1 + w351061.ht t) ≤ a * (H + 1 + (b * (c * (H + w697787 K)) + v088870 b K)) :=
    mul_le_mul_of_nonneg_left (by linarith) ha0
  have w354342 : a * (H + 1 + (b * (c * (H + w697787 K)) + v088870 b K)) =
      (a + e * b) * H + a + e * b * w697787 K + a * v088870 b K := by rw [← w824431]; ring
  have w758808 : e * b ≤ e * S := mul_le_mul_of_nonneg_left w438847 he0
  have w944894 : e * S + e ≤ C := by rw [w784561]; linarith
  have w040587 : (a + e * b) * H ≤ C * H := mul_le_mul_of_nonneg_right (by linarith) w152520
  have t1 : a ≤ v088870 C K := by linarith
  have w823203 : e * b * w697787 K ≤ v088870 C K :=
    (mul_le_mul_of_nonneg_right (by linarith : e * b ≤ C) hE).trans hCE
  have t2 : a * v088870 b K ≤ v088870 C K := by
    have e1 : a * v088870 b K ≤ a * v088870 S K := mul_le_mul_of_nonneg_left (hmono b S w418262) ha0
    have e2 : (p : ℝ) * v088870 S K ≤ v088870 (p * S) K := hmul S p
    have w694113 := hmono _ _ hpS
    rw [w629055] at e2
    linarith
  linarith

end w439130.w906888
