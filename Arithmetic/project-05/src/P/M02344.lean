module
public import P.M76318

@[expose] public section

namespace w387988.w703637

private lemma w735450 (F : MvPolynomial (Fin 0) ℤ) (hF : F ≠ 0) (H : ℕ)
    (hH : ∀ s, |F.coeff s| ≤ (H : ℤ)) (x : Fin 0 → ℤ) (p : ℕ) (hp : p.Prime) (w487474 : H < p) :
    ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F := by
  intro hdvd
  have w807590 : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.eq_C_of_isEmpty F
  have hc : F.coeff 0 ≠ 0 := by
    intro h0
    exact hF (by rw [w807590, h0, map_zero])
  rw [w807590, MvPolynomial.eval_C] at hdvd
  have hle : ((p : ℤ) ^ 2).natAbs ≤ (F.coeff 0).natAbs := Int.natAbs_le_of_dvd_ne_zero hdvd hc
  have w702812 : (F.coeff 0).natAbs ≤ H := by
    have := hH 0
    rw [Int.abs_eq_natAbs] at this
    omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpp : p ≤ p ^ 2 := by nlinarith
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hle
  omega

theorem w225168 : w205136 := by
  classical
  intro C F hF e H hsize a b X _ lo hi _
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have w725415 : w384475 F (w060991 0 e H a b) lo hi = 0 := by
    unfold w384475
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨p, hp, hpz, hdvd⟩
    exact w735450 F hF0 H hsize.2 x p hp (by simpa [w060991] using hpz) hdvd
  rw [w725415, Nat.cast_zero]
  positivity

end w387988.w703637

end
