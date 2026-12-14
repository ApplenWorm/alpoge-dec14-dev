module
public import P.M04352

@[expose] public section

namespace w387988.w875162.w445806

open w351061 Real Module MvPolynomial

namespace w237199

private theorem w369975 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ P.support, |(P.coeff m : ℝ)| = (v563674 P : ℝ) := by
  simp [v563674, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]

private theorem w055666 {n : ℕ} {B : ℝ} (hB : 1 ≤ B) (hn : (n : ℝ) ≤ B) :
    Real.log n ≤ Real.log B := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using Real.log_nonneg hB
  · exact Real.log_le_log (by exact_mod_cast hpos) hn

private theorem w266657 {p : ℕ} (Λ : PeriodPair) (i : w314900 p) :
    w050872 Λ i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      w050872 Λ i = Λ.weierstrassP (w734033 Λ h a) ∨
        w050872 Λ i = Λ.derivWeierstrassP (w734033 Λ h a) := by
  rcases i with _ | ⟨_ | _, h, a⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h, a, Or.inl rfl⟩
  · exact Or.inr ⟨h, a, Or.inr rfl⟩

end w237199

open w237199 in
theorem w300758 : w237199 := by
  intro w065240 w534117 w606282 w277716 w323237 w821411 p _ L _ j Λ A N T S b a k hp w418967 w779677 hN hT hS hb ha hk
  choose Q hQ using w065240
  have w560890 := w606282 p Λ Q N S b a k hp (fun r z hz => (hQ r).2.2 Λ z hz)
  obtain ⟨γ, hγ⟩ := w323237 p L j Λ A Q N S b a k w779677 hS
  rw [w560890, ← hγ]
  by_cases w528902 : γ = 0
  · left
    simp [w528902]
  right
  set l := v563462 (finrank ℚ L) (ht j) p with hl
  have w800715 := (w534117 p L j Λ A l hp w418967 w779677 rfl).2.2 (w314900 p) (w231546 Q S b a k)
    (w050872 Λ) γ (w266657 Λ) hγ w528902
  obtain ⟨w795580, hlen⟩ := w277716 p Q N T S b a k (fun r => ⟨(hQ r).1, (hQ r).2.1⟩) hN hb ha hk
  have w857782 : 1 ≤ T := by omega
  have w774704 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hnum := w821411 (finrank ℚ L) p T (ht j) (by omega) w857782 hT w774704
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have w308160 : 0 ≤ l := by
    have := Real.log_nonneg hp1
    simp only [hl, v563462]
    positivity
  have hB : (1 : ℝ) ≤ 7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T := by
    have w902941 : (1 : ℝ) ≤ T := by exact_mod_cast w857782
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 10 := one_le_pow₀ hp1
    have h2 : (1 : ℝ) ≤ (14 * (T : ℝ) ^ 2) ^ T := one_le_pow₀ (by nlinarith)
    nlinarith
  have w463900 : Real.log (∑ m ∈ (w231546 Q S b a k).support,
      |((w231546 Q S b a k).coeff m : ℝ)|) ≤ Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) := by
    rw [w369975]
    exact w055666 hB (by exact_mod_cast hlen)
  have w237745 : ((w231546 Q S b a k).totalDegree : ℝ) ≤ T + 3 := by exact_mod_cast w795580
  have hsum : (finrank ℚ L : ℝ) * Real.log (∑ m ∈ (w231546 Q S b a k).support,
      |((w231546 Q S b a k).coeff m : ℝ)|) + l / 10 * (w231546 Q S b a k).totalDegree ≤
      l ^ 2 * T / 10 := by
    have h1 := mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg (finrank ℚ L) : (0 : ℝ) ≤ finrank ℚ L)
    have h2 := mul_le_mul_of_nonneg_left w237745 (by positivity : (0 : ℝ) ≤ l / 10)
    linarith
  have hpos : 0 < ‖((γ : v864631) : ℂ)‖ := by
    rw [norm_pos_iff]
    exact_mod_cast w528902
  calc Real.exp (-(l ^ 2 * T / 10)) ≤ Real.exp (Real.log ‖((γ : v864631) : ℂ)‖) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = ‖((γ : v864631) : ℂ)‖ := Real.exp_log hpos

end w387988.w875162.w445806
