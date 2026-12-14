module
public import P.M53410
public import P.M58944

@[expose] public section

namespace w387988

private lemma w872041 {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (z : ℂ) : P.weierstrassP z = Q.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP,
    ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma w866108 {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (z : ℂ) : P.derivWeierstrassP z = Q.derivWeierstrassP z := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP,
    ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

theorem w234534 {L₁ L₂ L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ a * z ∈ L₂.lattice) {s : Finset ℂ} (hs : w464293 L₁ L' s)
    (z : ℂ) :
    L₂.weierstrassP (a * z) = a⁻¹ ^ 2 *
        (L₁.weierstrassP z + ∑ t ∈ s, (L₁.weierstrassP (z - t) - L₁.weierstrassP t)) ∧
      L₂.derivWeierstrassP (a * z) =
        a⁻¹ ^ 3 * (L₁.derivWeierstrassP z + ∑ t ∈ s, L₁.derivWeierstrassP (z - t)) := by
  obtain ⟨L₀, w706792, -, -, hP⟩ := w577245 L₂ ha
  have w119982 : L₀.lattice = L'.lattice := by
    ext w
    rw [w706792, hL']
  obtain ⟨h₁, h₂⟩ := hP z
  constructor
  · rw [← w164766 hs z, ← w872041 w119982, h₁, ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]
  · rw [← w265998 hs z, ← w866108 w119982, h₂,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]

end w387988
