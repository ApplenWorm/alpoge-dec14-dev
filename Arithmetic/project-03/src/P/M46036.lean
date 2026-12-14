module
public import P.M67380

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494.w579866
open Polynomial

namespace w118863
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] (O : ValuationSubring K)

theorem w738787 {x : K'}
    (h : ∀ V : ValuationSubring K', (∀ a : O, algebraMap K K' a ∈ V) → x ∈ V) :
    ((algebraMap K K').comp O.subtype).IsIntegralElem x := by
  letI : Algebra O K' := ((algebraMap K K').comp O.subtype).toAlgebra
  by_contra hx
  have hxR : x ∉ (integralClosure O K').toSubring := hx
  obtain ⟨V, hle, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  exact hxV (h V fun a => hle (isIntegral_algebraMap : IsIntegral O (algebraMap O K' a)))

end w118863

open w118863 in
public theorem w605998 : w118863 := by
  intro K K' _ _ _ O O' halg hO y hy
  have hint : ∀ x : K', (∀ V : ValuationSubring K', (∀ a : O, algebraMap K K' a ∈ V) → x ∈ V) →
      ((algebraMap K K').comp O.subtype).IsIntegralElem x := fun x hx => w738787 O hx
  by_cases hy0 : y = 0
  · exact ⟨0, 1, hint 0 fun V _ => V.zero_mem, hint 1 fun V _ => V.one_mem, one_ne_zero,
      by rw [inv_one]; exact O'.one_mem, by rw [hy0, zero_mul]⟩
  have w869306 : ∀ z : K, algebraMap K K' z ∈ O' ↔ z ∈ O := fun z => by
    rw [← hO, ValuationSubring.mem_comap]
  set p := minpoly K y
  set n := p.natDegree
  have w295639 : p.Monic := minpoly.monic (halg.isAlgebraic y).isIntegral
  obtain ⟨i₀, w168342, hi₀⟩ := (Finset.range (n + 1)).exists_max_image (fun i => O.valuation (p.coeff i))
    ⟨n, Finset.mem_range.2 n.lt_succ_self⟩
  set S := (Finset.range (n + 1)).filter fun i => O.valuation (p.coeff i) = O.valuation (p.coeff i₀)
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨w168342, rfl⟩⟩
  set k := S.max' hS
  obtain ⟨w815056, hkv⟩ := Finset.mem_filter.1 (S.max'_mem hS)
  have w999132 : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 w815056)
  have hpos : 0 < O.valuation (p.coeff k) := by
    rw [hkv]
    refine lt_of_lt_of_le ?_ (hi₀ n (Finset.mem_range.2 n.lt_succ_self))
    rw [show p.coeff n = 1 from w295639.coeff_natDegree, map_one]
    exact zero_lt_one
  have w532320 : p.coeff k ≠ 0 := fun h => by
    rw [h, map_zero] at hpos
    exact lt_irrefl _ hpos
  have hbO : ∀ i, p.coeff i / p.coeff k ∈ O := fun i => by
    rw [← O.valuation_le_one_iff]
    by_cases hi : i ≤ n
    · rw [map_div₀, div_le_one₀ hpos, hkv]
      exact hi₀ i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    · rw [p.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi), zero_div, map_zero]
      exact zero_le'
  have w780458 : ∀ i, k < i → O.valuation (p.coeff i / p.coeff k) < 1 := fun i hki => by
    by_cases hi : i ≤ n
    · rw [map_div₀, div_lt_one₀ hpos]
      refine lt_of_le_of_ne (hkv ▸ hi₀ i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) fun heq => ?_
      have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi), heq.trans hkv⟩
      exact absurd (S.le_max' i hiS) (not_le.2 hki)
    · rw [p.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi), zero_div, map_zero]
      exact zero_lt_one
  have hb1 : ∀ i, k < i → O'.valuation (algebraMap K K' (p.coeff i / p.coeff k)) < 1 := fun i hki => by
    have hle : O'.valuation (algebraMap K K' (p.coeff i / p.coeff k)) ≤ 1 :=
      (O'.valuation_le_one_iff _).2 ((w869306 _).2 (hbO i))
    refine lt_of_le_of_ne hle fun h1 => ?_
    have w055743 : p.coeff i / p.coeff k ≠ 0 := by
      intro h0
      rw [h0, map_zero, map_zero] at h1
      exact zero_ne_one h1
    have hinv : (p.coeff i / p.coeff k)⁻¹ ∈ O := by
      rw [← w869306, map_inv₀, ← O'.valuation_le_one_iff, map_inv₀, h1, inv_one]
    rw [← O.valuation_le_one_iff, map_inv₀] at hinv
    have w598398 : 0 < O.valuation (p.coeff i / p.coeff k) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w055743)
    exact absurd hinv (not_le.2 ((one_lt_inv₀ w598398).2 (w780458 i hki)))
  have hyv : O'.valuation y ≤ 1 := (O'.valuation_le_one_iff _).2 hy
  set s := ∑ i ∈ Finset.Ico k (n + 1), algebraMap K K' (p.coeff i / p.coeff k) * y ^ (i - k) with hs
  set low := ∑ i ∈ Finset.range k, algebraMap K K' (p.coeff i / p.coeff k) * y ^ i with w800715
  have hrel : low + y ^ k * s = 0 := by
    have hsum : ∑ i ∈ Finset.range (n + 1), algebraMap K K' (p.coeff i / p.coeff k) * y ^ i = 0 := by
      have h0 : aeval y p = 0 := minpoly.aeval K y
      rw [aeval_eq_sum_range] at h0
      have h2 : ∑ i ∈ Finset.range (n + 1), algebraMap K K' (p.coeff i / p.coeff k) * y ^ i =
          algebraMap K K' (p.coeff k)⁻¹ * ∑ i ∈ Finset.range (n + 1), p.coeff i • y ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, ← mul_assoc, ← map_mul, div_eq_inv_mul]
      rw [h2, h0, mul_zero]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le w999132)] at hsum
    rw [hs, Finset.mul_sum]
    convert hsum using 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.1 hi).1]
  have hvs : O'.valuation s = 1 := by
    have hsplit : s = 1 + ∑ i ∈ (Finset.Ico k (n + 1)).erase k, algebraMap K K' (p.coeff i / p.coeff k) * y ^ (i - k) := by
      rw [hs, ← Finset.add_sum_erase _ _ (Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_of_le w999132⟩),
        div_self w532320, map_one, one_mul, Nat.sub_self, pow_zero]
    rw [hsplit]
    refine Valuation.map_one_add_of_lt _ (Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_)
    obtain ⟨w264240, hi1⟩ := Finset.mem_erase.1 hi
    have hki : k < i := lt_of_le_of_ne (Finset.mem_Ico.1 hi1).1 (Ne.symm w264240)
    rw [map_mul, map_pow]
    exact mul_lt_one_of_lt_of_le (hb1 i hki) (pow_le_one' hyv _)
  have hs0 : s ≠ 0 := fun h => by
    rw [h, map_zero] at hvs
    exact zero_ne_one hvs
  have w585401 : s⁻¹ ∈ O' := by
    rw [← O'.valuation_le_one_iff, map_inv₀, hvs, inv_one]
  have w869464 : ∀ V : ValuationSubring K', (∀ a : O, algebraMap K K' a ∈ V) → s ∈ V ∧ y * s ∈ V := by
    intro V hV
    have w632953 : ∀ i, algebraMap K K' (p.coeff i / p.coeff k) ∈ V := fun i => hV ⟨_, hbO i⟩
    rcases V.mem_or_inv_mem y with hyV | hyV
    · have w127074 : s ∈ V := sum_mem fun i _ => mul_mem (w632953 i) (pow_mem hyV _)
      exact ⟨w127074, mul_mem hyV w127074⟩
    have w462571 : ∀ j ≤ k, y ^ j * y⁻¹ ^ k ∈ V := fun j hj => by
      rw [← Nat.add_sub_cancel' hj, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hy0, one_pow, one_mul]
      exact pow_mem hyV _
    have hA : ∀ e ≤ 1, y ^ e * (low * y⁻¹ ^ k) ∈ V := fun e he => by
      rw [w800715, Finset.sum_mul, Finset.mul_sum]
      refine sum_mem fun i hi => ?_
      have hik : i + e ≤ k := by
        have := Finset.mem_range.1 hi
        omega
      rw [show y ^ e * (algebraMap K K' (p.coeff i / p.coeff k) * y ^ i * y⁻¹ ^ k) =
        algebraMap K K' (p.coeff i / p.coeff k) * (y ^ (i + e) * y⁻¹ ^ k) by ring]
      exact mul_mem (w632953 i) (w462571 _ hik)
    have hsy : s = -(low * y⁻¹ ^ k) := by
      calc s = y⁻¹ ^ k * (y ^ k * s) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hy0, one_pow, one_mul]
        _ = y⁻¹ ^ k * (-low) := by rw [eq_neg_of_add_eq_zero_right hrel]
        _ = -(low * y⁻¹ ^ k) := by ring
    refine ⟨?_, ?_⟩
    · rw [hsy]
      exact neg_mem (by simpa using hA 0 zero_le_one)
    · rw [hsy, mul_neg]
      exact neg_mem (by simpa using hA 1 le_rfl)
  exact ⟨y * s, s, hint _ fun V hV => (w869464 V hV).2, hint _ fun V hV => (w869464 V hV).1, hs0, w585401, rfl⟩

end w439130.w611278.w561494.w579866
