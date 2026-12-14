module
public import P.M76093
import Mathlib.Combinatorics.Nullstellensatz

public section
namespace w439130.w250134.w618655

section OneVariable
open Polynomial

private noncomputable def w678152 {K : Type} [Field K] [DecidableEq K]
    (ν : K[X]) : Finset K :=
  ν.roots.toFinset.filter fun r => (derivative ν).eval r ≠ 0

private theorem w486121 {K : Type} [Field K] [IsAlgClosed K]
    [DecidableEq K] {ν : K[X]} (hν : ν ≠ 0) :
    ν ∣ derivative ν ^ 2 * ∏ r ∈ w678152 ν, (X - C r) := by
  set s := ∏ r ∈ w678152 ν, (X - C r)
  by_cases hq : derivative ν ^ 2 * s = 0
  · rw [hq]
    exact dvd_zero _
  refine (IsAlgClosed.splits ν).dvd_of_roots_le_roots hν (Multiset.le_iff_count.2 fun r => ?_)
  have hd : derivative ν ≠ 0 := fun h => hq (by simp [h])
  have hs : s ≠ 0 := right_ne_zero_of_mul hq
  rw [pow_two] at hq ⊢
  rw [count_roots, count_roots, rootMultiplicity_mul hq,
    rootMultiplicity_mul (left_ne_zero_of_mul hq)]
  have key := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero ν r hd
  by_cases hm : 1 < rootMultiplicity r ν
  · omega
  by_cases h0 : rootMultiplicity r ν = 0
  · omega
  have w432456 : ν.IsRoot r := (rootMultiplicity_pos hν).1 (Nat.pos_of_ne_zero h0)
  have w197245 : (derivative ν).eval r ≠ 0 := fun h =>
    hm ((one_lt_rootMultiplicity_iff_isRoot hν).2 ⟨w432456, h⟩)
  have hsr : s.IsRoot r := by
    rw [IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.2
      ⟨Multiset.mem_toFinset.2 ((mem_roots hν).2 w432456), w197245⟩) (by simp)
  have := (rootMultiplicity_pos hs).2 hsr
  omega

end OneVariable

open MvPolynomial

theorem w935987 : w850287 := by
  intro K β _ _ _ ν h hν hh
  classical
  set I := Ideal.span (Set.range fun b => (Polynomial.aeval (X b) (ν b) : MvPolynomial β K))
  have w157548 : ∀ b, Polynomial.aeval (X b) (Polynomial.derivative (ν b)) ^ 2 *
      ∏ r ∈ w678152 (ν b), (X b - C r) ∈ I := by
    intro b
    obtain ⟨q, hq⟩ := w486121 (hν b)
    have := congrArg (Polynomial.aeval (X b : MvPolynomial β K)) hq
    simp only [map_mul, map_pow, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      algebraMap_eq] at this
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨b, rfl⟩)
  have w728137 : ∀ b, Polynomial.aeval (X b) (Polynomial.derivative (ν b)) ^ 2 ∣
      (∏ b, Polynomial.aeval (X b) (Polynomial.derivative (ν b)) : MvPolynomial β K) ^ 2 :=
    fun b => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ b)) 2
  by_cases w713276 : ∀ b, (w678152 (ν b)).Nonempty
  · obtain ⟨c, -, hc⟩ := combinatorial_nullstellensatz_exists_linearCombination _ w713276 h
      fun x hx => hh x fun b => by
        obtain ⟨hr, hd⟩ := Finset.mem_filter.1 (hx b)
        exact ⟨(Polynomial.mem_roots (hν b)).1 (Multiset.mem_toFinset.1 hr), hd⟩
    rw [hc, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
    exact Ideal.sum_mem _ fun b _ => Ideal.mem_of_dvd _
      (mul_dvd_mul (w728137 b) (dvd_mul_left _ _)) (w157548 b)
  · push Not at w713276
    obtain ⟨b, hb⟩ := w713276
    have := w157548 b
    rw [hb, Finset.prod_empty, mul_one] at this
    exact Ideal.mem_of_dvd _ (dvd_mul_of_dvd_left (w728137 b) h) this

end w439130.w250134.w618655
