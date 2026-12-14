import Mathlib

set_option autoImplicit false
namespace w675311.w600817
open MvPolynomial
variable {k K ι κ : Type} [Field k] [Field K] [Algebra k K] (z : ι → K)
def Le (k : Type) [Field k] [Algebra k K] (z : ι → K) (l : ℕ) (a : K) : Prop :=
  ∀ (O : ValuationSubring K) (γ : O.ValueGroup), (∀ c : k, algebraMap k K c ∈ O) → 1 ≤ γ → (∀ i, O.valuation (z i) ≤ γ) → O.valuation a ≤ γ ^ l
theorem w236842 (P : MvPolynomial ι k) : ∃ l, Le k z l (aeval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun O γ o _ _ => by simpa using (O.valuation_le_one_iff _).2 (o a)⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, fun O γ o g h => by
      rw [map_add]
      exact O.valuation.map_add_le ((ha O γ o g h).trans (pow_le_pow_right₀ g (by omega))) ((hb O γ o g h).trans (pow_le_pow_right₀ g (by omega)))⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨a + 1, fun O γ o g h => by
      rw [map_mul, map_mul, aeval_X, pow_succ]
      exact mul_le_mul' (ha O γ o g h) (h i)⟩
theorem v122109 {w : K} (h : IsAlgebraic (IntermediateField.adjoin k (Set.range z)) w) :
    ∃ (P : MvPolynomial ι k) (l : ℕ), aeval z P ≠ 0 ∧ Le k z l (aeval z P) ∧ Le k z l (aeval z P * w) := by
  obtain ⟨p, p0, e⟩ := IntermediateField.isAlgebraic_adjoin_iff.1 h
  choose P hP using fun n => (Algebra.adjoin_range_eq_range_aeval k z).le (p.coeff n).2
  replace hP : ∀ n, aeval z (P n) = p.coeff n := hP
  choose l hl using fun n => w236842 z (P n)
  have n0 : aeval z (P p.natDegree) ≠ 0 := fun q => Polynomial.leadingCoeff_ne_zero.2 p0 (Subtype.ext ((hP _).symm.trans q))
  have b : ∀ n ≤ p.natDegree, Le k z ((Finset.range (p.natDegree + 1)).sup l) (aeval z (P n)) := fun n m O γ o g h =>
    (hl n O γ o g h).trans (pow_le_pow_right₀ g (Finset.le_sup (Finset.mem_range_succ_iff.2 m)))
  refine ⟨_, _, n0, b _ le_rfl, fun O γ o g h => ?_⟩
  by_contra! lt
  rw [map_mul] at lt
  have x1 : 1 ≤ O.valuation w := (le_total _ _).resolve_right fun q => lt.not_ge ((mul_le_of_le_one_right' q).trans (b _ le_rfl O γ o g h))
  have x0 : 0 < O.valuation w := zero_lt_one.trans_le x1
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at e
  simp only [Subalgebra.smul_def, smul_eq_mul, ← hP] at e
  have : O.valuation (∑ i ∈ Finset.range p.natDegree, aeval z (P i) * w ^ i) < O.valuation (aeval z (P p.natDegree)) * O.valuation w ^ p.natDegree :=
    O.valuation.map_sum_lt (mul_ne_zero ((map_ne_zero _).2 n0) (pow_pos x0 _).ne') fun i hi => by
      rw [map_mul, map_pow]
      refine ((mul_le_mul' (b i (Finset.mem_range.1 hi).le O γ o g h) le_rfl).trans_lt (mul_lt_mul_of_pos_right lt (pow_pos x0 _))).trans_le ?_
      rw [mul_assoc, ← pow_succ']
      exact mul_le_mul' le_rfl (pow_le_pow_right₀ x1 (Finset.mem_range.1 hi))
  rw [e, Valuation.map_neg, map_mul, map_pow] at this
  exact lt_irrefl _ this
theorem all [Fintype κ] {w : κ → K} (h : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range z)) (w i)) :
    ∃ (P : MvPolynomial ι k) (l : ℕ), aeval z P ≠ 0 ∧ Le k z l (aeval z P) ∧ ∀ i, Le k z l (aeval z P * w i) := by
  classical
  choose P l n a b using fun i => v122109 z (h i)
  refine ⟨∏ i, P i, ∑ i, l i, by simpa [Finset.prod_eq_zero_iff] using n, fun O γ o g h => ?_, fun i O γ o g h => ?_⟩
  · rw [map_prod, map_prod, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' fun j _ => a j O γ o g h
  · rw [map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, map_mul, map_prod]
    exact mul_le_mul' (Finset.prod_le_prod' fun j _ => a j O γ o g h) (b i O γ o g h)
end w675311.w600817
