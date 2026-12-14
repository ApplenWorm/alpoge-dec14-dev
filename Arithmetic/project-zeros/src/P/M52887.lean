import Mathlib
import P.M33870
import P.M00242

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal in
theorem w955859 (c : w043154 K)
    (hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (span {a}) c.modulus → c.toFun (span {a}) = 1)
    {I I' : (Ideal (𝓞 K))⁰} (h : ClassGroup.mk0 I = ClassGroup.mk0 I')
    (hI : IsCoprime (I : Ideal (𝓞 K)) c.modulus) (hI' : IsCoprime (I' : Ideal (𝓞 K)) c.modulus) :
    c.toFun I = c.toFun I' := by
  classical
  obtain ⟨x, y, hx, hy, hxy⟩ := (ClassGroup.mk0_eq_mk0_iff).1 h
  have w110930 : (I' : Ideal (𝓞 K)) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]; exact mem_nonZeroDivisors_iff_ne_zero.mp I'.2
  obtain ⟨t, ht, htm, w846707⟩ : ∃ t ∈ (I' : Ideal (𝓞 K)), t - 1 ∈ c.modulus ∧ t ≠ 0 := by
    obtain ⟨i, hi, j, hj, hij⟩ := Ideal.isCoprime_iff_exists.1 hI'
    by_cases w802658 : i = 0
    · have htop : c.modulus = ⊤ := by
        rw [w802658, zero_add] at hij
        rw [hij] at hj
        exact (Ideal.eq_top_iff_one _).2 hj
      obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w110930
      exact ⟨s, hs, htop ▸ Submodule.mem_top, hs0⟩
    · refine ⟨i, hi, ?_, w802658⟩
      have e : i - 1 = -j := by rw [← hij]; ring
      rw [e]; exact c.modulus.neg_mem hj
  have w500833 : y * t ∈ Ideal.span {x} * (I : Ideal (𝓞 K)) := by
    rw [hxy]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self y) ht
  obtain ⟨u, hu⟩ : ∃ u, u * x = y * t := Ideal.mem_span_singleton'.1 (Ideal.mul_le_left w500833)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hu
    exact mul_ne_zero hy w846707 hu.symm
  have hx' : Ideal.span {x} ≠ (0 : Ideal (𝓞 K)) := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have key : Ideal.span {t} * (I : Ideal (𝓞 K)) = Ideal.span {u} * (I' : Ideal (𝓞 K)) := by
    apply mul_left_cancel₀ hx'
    calc Ideal.span {x} * (Ideal.span {t} * (I : Ideal (𝓞 K)))
        = Ideal.span {t} * (Ideal.span {x} * (I : Ideal (𝓞 K))) := mul_left_comm _ _ _
      _ = Ideal.span {t} * (Ideal.span {y} * (I' : Ideal (𝓞 K))) := by rw [hxy]
      _ = Ideal.span {y * t} * (I' : Ideal (𝓞 K)) := by
        rw [← Ideal.span_singleton_mul_span_singleton, ← mul_assoc, mul_comm (Ideal.span {t})]
      _ = Ideal.span {u * x} * (I' : Ideal (𝓞 K)) := by rw [hu]
      _ = Ideal.span {x} * (Ideal.span {u} * (I' : Ideal (𝓞 K))) := by
        rw [← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {u}), mul_assoc]
  have htc : IsCoprime (Ideal.span {t}) c.modulus := by
    refine Ideal.isCoprime_iff_exists.2 ⟨t, Ideal.mem_span_singleton_self t, 1 - t, ?_, by ring⟩
    rw [← neg_sub]; exact c.modulus.neg_mem htm
  have w728137 : IsCoprime (Ideal.span {u} * (I' : Ideal (𝓞 K))) c.modulus := by
    rw [← key]; exact htc.mul_left hI
  have huc : IsCoprime (Ideal.span {u}) c.modulus := w728137.of_mul_left_left
  have e := congrArg c.toFun key
  rw [c.map_mul, c.map_mul, hc t w846707 htc, hc u hu0 huc, one_mul, one_mul] at e
  exact e

end w838313

end v648205
