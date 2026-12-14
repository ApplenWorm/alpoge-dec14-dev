module
public import Q.M18194

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

namespace w071471

theorem w899930 (w : σ → ℕ) : weightedTotalDegree w (1 : MvPolynomial σ k) = 0 :=
  Nat.le_zero.1 ((w738450 0 _).1 (by simpa using (w821299.C (w := w) 0 (1 : k))))

theorem w863627 (w : σ → ℕ) {F : MvPolynomial σ k} (hF : F ≠ 0) (a : ℕ) :
    weightedTotalDegree w (F ^ a) = a * weightedTotalDegree w F := by
  induction a with
  | zero =>
    rw [pow_zero, zero_mul, w899930]
  | succ n ih => rw [pow_succ, w139975 (pow_ne_zero _ hF) hF, ih]; ring

theorem gen (w : σ → ℕ) {s : ℕ} (hs : 0 < s) (P : MvPolynomial σ k) (hP : P ≠ 0) :
    ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ P = U * P₁ ∧ U ∣ H ^ r ∧
      s * weightedTotalDegree w H ≤ 2 * weightedTotalDegree w U ∧
      ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  induction P using (wellFounded_dvdNotUnit (α := MvPolynomial σ k)).induction with
  | _ P ih =>
  by_cases w264725 : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → 2 * a < s
  · exact ⟨1, 1, P, 0, one_ne_zero, (one_mul P).symm, dvd_refl _, by simp only [w899930]; omega, w264725⟩
  push Not at w264725
  obtain ⟨F, a, hF, ⟨Q, hQ⟩, ha⟩ := w264725
  have w350689 : a ≠ 0 := by omega
  have w657791 : F ^ a ≠ 0 := pow_ne_zero _ hF.ne_zero
  have w307765 : Q ≠ 0 := by
    rintro rfl; rw [mul_zero] at hQ; exact hP hQ
  have hlt : DvdNotUnit Q P :=
    ⟨w307765, F ^ a, fun hu => hF.not_isUnit ((isUnit_pow_iff w350689).1 hu), by rw [hQ, mul_comm]⟩
  obtain ⟨H', U', P₁, r', w837062, hQe, hU', w795580, w220781⟩ := ih Q hlt w307765
  have w009231 : U' ≠ 0 := left_ne_zero_of_mul (hQe ▸ w307765)
  refine ⟨F * H', F ^ a * U', P₁, a + r', mul_ne_zero hF.ne_zero w837062, by rw [hQ, hQe, mul_assoc],
    ?_, ?_, w220781⟩
  · rw [mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (hU'.trans (pow_dvd_pow _ (by omega)))
  · rw [w139975 hF.ne_zero w837062, w139975 w657791 w009231, w863627 w hF.ne_zero]
    have h1 := Nat.mul_le_mul_right (weightedTotalDegree w F) ha
    nlinarith

end w071471

theorem split (w : σ → ℕ) {P : MvPolynomial σ k} {N s M : ℕ} (hP : P ≠ 0) (hN : w821299 w N P) (hs : 0 < s)
    (hM : N ≤ M * s) : ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ w821299 w (2 * M) H ∧ P = U * P₁ ∧
      U ∣ H ^ r ∧ ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  obtain ⟨H, U, P₁, r, hH, hPe, hU, w795580, w220781⟩ := w071471.gen w hs P hP
  refine ⟨H, U, P₁, r, hH, ?_, hPe, hU, w220781⟩
  have w416294 : U ≠ 0 := left_ne_zero_of_mul (hPe ▸ hP)
  have hP1 : P₁ ≠ 0 := right_ne_zero_of_mul (hPe ▸ hP)
  rw [w738450] at hN ⊢
  rw [hPe, w139975 w416294 hP1] at hN
  have h2 : s * weightedTotalDegree w H ≤ s * (2 * M) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hs

end w548559
