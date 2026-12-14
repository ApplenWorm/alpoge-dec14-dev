import P.M96061

open Polynomial

namespace w439130.w733592.w096420

variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]

omit [CharZero k] in
private theorem w504466 {O : ValuationSubring L} {E : IntermediateField k L} {ε : L}
    (hε : ε ∈ O) {Q : E[X]} (hQ : ∀ i, (Q.coeff i : L) ∈ O) : aeval ε Q ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hQ i) (pow_mem hε i)

private theorem v827835 {O : ValuationSubring L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    {m : ℕ} (hm : m ≠ 0) : O.valuation (m : L) = 1 := by
  have w713276 : (m : L) ≠ 0 := by
    rw [← map_natCast (algebraMap k L)]
    exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)
  have hinv : (m : L)⁻¹ ∈ O := by
    rw [← map_natCast (algebraMap k L), ← map_inv₀]
    exact hk _
  have hu : IsUnit (⟨(m : L), natCast_mem O m⟩ : O) :=
    IsUnit.of_mul_eq_one (⟨(m : L)⁻¹, hinv⟩ : O) (Subtype.ext (by simp [w713276]))
  exact (O.valuation_eq_one_iff _).mp hu

theorem w037921 {O : ValuationSubring L} {E : IntermediateField k L} {ε : L}
    (hk : ∀ a : k, algebraMap k L a ∈ O) (hε : O.valuation ε = 1)
    (h : ∃ Q : E[X], (∀ i, (Q.coeff i : L) ∈ O) ∧ O.valuation (Q.leadingCoeff : L) = 1 ∧
      O.valuation (aeval ε Q) < 1) :
    ∃ Q : E[X], (∀ i, (Q.coeff i : L) ∈ O) ∧ O.valuation (aeval ε Q) < 1 ∧
      O.valuation (aeval ε (derivative Q)) = 1 := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have w355820 : ε ∈ O := (O.valuation_le_one_iff ε).mp hε.le
  have hP : ∃ n, ∃ Q : E[X], Q.natDegree = n ∧ (∀ i, (Q.coeff i : L) ∈ O) ∧
      O.valuation (Q.leadingCoeff : L) = 1 ∧ O.valuation (aeval ε Q) < 1 :=
    let ⟨Q, hQ⟩ := h; ⟨_, Q, rfl, hQ⟩
  obtain ⟨Q, w398051, w894379, hQl, w715335⟩ := Nat.find_spec hP
  refine ⟨Q, w894379, w715335, ?_⟩
  have w143865 : Q.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, leadingCoeff_C] at hQl
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at w715335
    exact absurd hQl (ne_of_lt w715335)
  have w058356 : ∀ i, ((derivative Q).coeff i : L) ∈ O := fun i => by
    rw [coeff_derivative]
    push_cast
    exact mul_mem (w894379 _) (add_mem (natCast_mem O i) (one_mem O))
  have hle : O.valuation (aeval ε (derivative Q)) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (w504466 w355820 w058356)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have w785565 : O.valuation ((derivative Q).leadingCoeff : L) = 1 := by
    rw [leadingCoeff_derivative]
    push_cast
    rw [map_mul, hQl, v827835 hk w143865, one_mul]
  have w159613 := Nat.find_min' hP ⟨derivative Q, rfl, w058356, w785565, hlt⟩
  rw [natDegree_derivative, ← w398051] at w159613
  omega

end w439130.w733592.w096420
