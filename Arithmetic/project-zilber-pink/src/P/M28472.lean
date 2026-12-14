import Mathlib
import P.M08264
import P.M25078
import P.M57149
import P.M87750

namespace v648205

namespace w052580

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem w469033 (n : ℕ) :
    (v481545.w253713 K n : ℂ) =
      ∑ χ : DirichletCharacter ℂ N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) +
        (w005992 N K n : ℂ) := by
  classical
  rw [← Finset.sum_mul]
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hn
    have w578897 : 1 ≤ k := hk
    have hΛ : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [w382296 (N := N) hp w578897]
    by_cases w237598 : p ∣ N
    · have key : v481545.w253713 K (p ^ k) = w005992 N K (p ^ k) := by
        unfold v481545.w253713 w005992
        refine finsum_congr fun v => Finset.sum_congr rfl fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        by_cases h : Ideal.absNorm v.asIdeal ^ j = p ^ k
        · have w710571 := w432856 v hp hj1 h
          have w606045 : (N : 𝓞 K) ∈ v.asIdeal := by
            obtain ⟨m, hm⟩ := w237598
            rw [hm, Nat.cast_mul]
            exact Ideal.mul_mem_right _ _ w710571
          rw [if_pos h, if_pos ⟨w606045, h⟩]
        · rw [if_neg h, if_neg (fun h' => h h'.2)]
      rw [if_neg (fun h => h.1 w237598), zero_mul, zero_add, key]
    · have w373821 : w005992 N K (p ^ k) = 0 := by
        unfold w005992
        refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        rw [if_neg]
        rintro ⟨w606045, h⟩
        exact w069768 v (w432856 v hp hj1 h)
          ((Nat.Prime.coprime_iff_not_dvd hp).2 w237598) w606045
      rw [w373821, w298892 (N := N) (K := K) hp w237598 w578897, hΛ]
      by_cases ho : orderOf (p : ZMod N) ∣ k
      · rw [if_pos ho, if_pos ⟨w237598, ho⟩]
        push_cast
        ring
      · rw [if_neg ho, if_neg (fun h => ho h.2)]
        push_cast
        ring
  · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hn
    have hK : v481545.w253713 K n = 0 := by
      unfold v481545.w253713
      refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [if_neg]
      intro h
      exact hn (h ▸ w651548 v hj1)
    have w373821 : w005992 N K n = 0 := by
      unfold w005992
      refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [if_neg]
      rintro ⟨-, h⟩
      exact hn (h ▸ w651548 v hj1)
    rw [hK, w373821, hΛ]
    simp

end w052580

end v648205
