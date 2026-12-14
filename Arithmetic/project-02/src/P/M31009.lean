import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace w439130.v240138.w558538
open Polynomial Finset

variable {F L : Type*} [Field F] [Field L] [Algebra F L] (V : ValuationSubring L)

theorem w986015 {x y : L} (hx : V.valuation x < 1) (hy : y ∈ V) : V.valuation (x * y) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff y).2 hy)) hx

theorem w629804 {x y : L} (hx : x ∈ V) (hy : V.valuation y < 1) : V.valuation (x * y) < 1 := by
  rw [mul_comm]; exact w986015 V hy hx

theorem w696316 {x : L} (h : V.valuation x < 1) : x ∈ V := (V.valuation_le_one_iff x).1 h.le

theorem w402970 [FiniteDimensional F L] [CharZero F] (hQ : ∀ q : ℚ, (q : L) ∈ V) {y : L}
    (hy : y ∈ V) (ht : ∀ k, 0 < k → V.valuation (algebraMap F L (Algebra.trace F L (y ^ k))) < 1) :
    V.valuation y < 1 := by
  classical
  have : CharZero L := (RingHom.charZero_iff (algebraMap F L).injective).1 inferInstance
  let Ω := AlgebraicClosure F
  have : CharZero Ω := (RingHom.charZero_iff (algebraMap F Ω).injective).1 inferInstance
  let z : (L →ₐ[F] Ω) → Ω := fun s => s y
  have hp : ∀ j, MvPolynomial.aeval z (MvPolynomial.psum (L →ₐ[F] Ω) ℚ j) =
      algebraMap F Ω (Algebra.trace F L (y ^ j)) := by
    intro j
    rw [trace_eq_sum_embeddings (E := Ω)]
    simp [MvPolynomial.psum, z, map_pow]
  have hE : ∀ k, ∃ e : F, algebraMap F Ω e = MvPolynomial.aeval z (MvPolynomial.esymm (L →ₐ[F] Ω) ℚ k) ∧
      algebraMap F L e ∈ V ∧ (0 < k → V.valuation (algebraMap F L e) < 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨1, by simp, by simp, by simp⟩
      choose! e he using ih
      have key := congrArg (MvPolynomial.aeval z) (MvPolynomial.mul_esymm_eq_sum (L →ₐ[F] Ω) ℚ k)
      simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast] at key
      have hs : ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 *
          MvPolynomial.aeval z (MvPolynomial.esymm (L →ₐ[F] Ω) ℚ a.1) *
            MvPolynomial.aeval z (MvPolynomial.psum (L →ₐ[F] Ω) ℚ a.2) =
          algebraMap F Ω (∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * e a.1 *
            Algebra.trace F L (y ^ a.2)) := by
        rw [map_sum]; refine sum_congr rfl fun a ha => ?_
        rw [← (he a.1 (mem_filter.1 ha).2).1, hp]; simp
      have w532320 : (k : Ω) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      refine ⟨(k : F)⁻¹ * ((-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k,
        (-1) ^ a.1 * e a.1 * Algebra.trace F L (y ^ a.2)), ?_, ?_⟩
      · rw [map_mul, map_mul, map_inv₀, map_natCast, map_pow, map_neg, map_one, ← hs, ← key,
          inv_mul_cancel_left₀ w532320]
      have w387345 : V.valuation (algebraMap F L ((k : F)⁻¹ * ((-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k,
          (-1) ^ a.1 * e a.1 * Algebra.trace F L (y ^ a.2)))) < 1 := by
        rw [(algebraMap F L).map_mul, (algebraMap F L).map_mul, map_inv₀, map_natCast, (algebraMap F L).map_pow,
          (algebraMap F L).map_neg, (algebraMap F L).map_one, map_sum]
        refine w629804 V (by have := hQ ((k : ℚ)⁻¹); rwa [Rat.cast_inv, Rat.cast_natCast] at this)
          (w629804 V
          (V.pow_mem (V.neg_mem _ V.one_mem) _) ?_)
        refine Valuation.map_sum_lt _ one_ne_zero fun a ha => ?_
        have h1 := (mem_filter.1 ha).2
        have h2 : 0 < a.2 := by have := mem_antidiagonal.1 (mem_filter.1 ha).1; omega
        rw [(algebraMap F L).map_mul, (algebraMap F L).map_mul, (algebraMap F L).map_pow, (algebraMap F L).map_neg,
          (algebraMap F L).map_one]
        exact w629804 V (V.mul_mem _ _ (V.pow_mem (V.neg_mem _ V.one_mem) _) (he a.1 h1).2.1) (ht _ h2)
      exact ⟨w696316 V w387345, fun _ => w387345⟩
  choose e he using hE
  have e0 : e 0 = 1 := (algebraMap F Ω).injective (by rw [(he 0).1]; simp)
  obtain w118748 : L →ₐ[F] Ω := IsAlgClosed.lift
  let s : Multiset Ω := (univ : Finset (L →ₐ[F] Ω)).val.map z
  set N := Multiset.card s with hN
  have w595136 : 0 < N := by
    rw [hN, Multiset.card_map]; exact Multiset.card_pos_iff_exists_mem.2 ⟨w118748, mem_univ _⟩
  have w844658 := congrArg (eval (z w118748)) (Multiset.prod_X_sub_X_eq_sum_esymm s)
  rw [eval_multiset_prod, Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨X - C (z w118748),
    Multiset.mem_map.2 ⟨z w118748, Multiset.mem_map.2 ⟨w118748, mem_univ _, rfl⟩, rfl⟩, by simp⟩),
    eval_finsetSum] at w844658
  have hw : w118748 (∑ j ∈ range (N + 1), (-1) ^ j * (algebraMap F L (e j) * y ^ (N - j))) = 0 := by
    rw [w844658, map_sum]; refine sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_pow, map_neg, map_one, AlgHom.commutes, eval_mul, eval_pow, eval_neg, eval_one,
      eval_C, eval_X]
    rw [(he j).1, ← hN, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hw' := (injective_iff_map_eq_zero w118748).1 w118748.toRingHom.injective _ hw
  rw [sum_range_succ', e0] at hw'
  simp only [pow_zero, map_one, one_mul, Nat.sub_zero] at hw'
  have w328037 : y ^ N = -∑ j ∈ range N, (-1) ^ (j + 1) * (algebraMap F L (e (j + 1)) * y ^ (N - (j + 1))) := by
    linear_combination hw'
  have hs : V.valuation (y ^ N) < 1 := by
    rw [w328037, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [← mul_assoc]
    exact w986015 V (w629804 V (V.pow_mem (V.neg_mem _ V.one_mem) _) ((he _).2.2 j.succ_pos))
      (V.pow_mem hy _)
  by_contra hc
  have h1 : V.valuation y = 1 := le_antisymm ((V.valuation_le_one_iff y).2 hy) (not_lt.1 hc)
  rw [map_pow, h1, one_pow] at hs
  exact lt_irrefl _ hs

end w439130.v240138.w558538
