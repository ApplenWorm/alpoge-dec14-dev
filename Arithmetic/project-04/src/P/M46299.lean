module
public import P.M04352

@[expose] public section

namespace w387988.w875162.w445806

open w351061 MvPolynomial

variable {p : ℕ}

private lemma w242963 (Λ : PeriodPair) : w030968 Λ (0 : Fin 2 → ZMod 2) = 0 := by
  simp [w030968]

private lemma w847936 (Λ : PeriodPair) (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p)
    (P : MvPolynomial (Fin 3) ℤ) :
    aeval (w050872 Λ) (rename (w559459 h a) P) =
      aeval ![Λ.weierstrassP (w734033 Λ h a), Λ.derivWeierstrassP (w734033 Λ h a),
        Λ.g₂ / 2] P := by
  have w573381 : w050872 Λ ∘ w559459 h a = ![Λ.weierstrassP (w734033 Λ h a),
      Λ.derivWeierstrassP (w734033 Λ h a), Λ.g₂ / 2] := by
    funext i
    fin_cases i <;> rfl
  rw [aeval_rename, w573381]

private lemma w278105 [NeZero p] (Λ : PeriodPair) {N : ℕ}
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    aeval (w050872 Λ) (∑ i, C (b i) * ∑ x ∈ S i m, (6 * X (some (false, 0, x)) ^ 2 - X none) :
        MvPolynomial (w314900 p) ℤ) =
      ∑ i, (b i : ℂ) * w396804 Λ (S i m) := by
  simp [w396804, w050872, w734033, w242963]

theorem w083159 : w271953 := by
  intro w837422 w720662 p _ Λ Q N S b a k hp hQ
  rw [w720662 p Λ _ _ k hp, w231546, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, w278105, map_sum]
  congr 1
  · simp [Finset.sum_apply]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_mul, w847936, w847936,
      ← hQ _ _ (w837422 p Λ (m 0) hp).1, ← hQ _ _ (w837422 p Λ (m 1) hp).2]
    simp [mul_assoc]

end w387988.w875162.w445806
