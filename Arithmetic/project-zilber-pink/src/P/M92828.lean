import Mathlib
import P.M33870
import P.M00242
import P.M32659

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal in
theorem w472786 (c : w043154 K) {a : 𝓞 K} (ha : a ≠ 0)
    (hcop : IsCoprime (span {a}) c.modulus) (h1 : w563351 c a ≠ 1) : w753007 c = 0 := by
  classical
  set Q := 𝓞 K ⧸ c.modulus
  have hout : ∀ x : Q, Ideal.Quotient.mk c.modulus (Quotient.out x) = x := fun x =>
    Quotient.out_eq x
  obtain ⟨i, hi, j, hj, hij⟩ := Ideal.isCoprime_iff_exists.mp hcop
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hi
  have hunit : IsUnit (Ideal.Quotient.mk c.modulus a) := by
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk c.modulus u, ?_⟩
    rw [← map_mul, mul_comm, ← map_one (Ideal.Quotient.mk c.modulus), Ideal.Quotient.eq, ← hij]
    simpa using hj
  set f : Q → ℂ := fun x => w563351 c (Quotient.out x) with hf
  have key : ∀ x : Q, f (hunit.unit * x) = w563351 c a * f x := by
    intro x
    simp only [hf]
    rw [← w577049]
    apply w823856
    rw [← Ideal.Quotient.eq, map_mul, hout, hout, IsUnit.unit_spec]
  have hS : ∑ᶠ x : Q, f x = w563351 c a * ∑ᶠ x : Q, f x := by
    rw [mul_finsum, ← finsum_comp_equiv (Units.mulLeft hunit.unit)]
    exact finsum_congr fun x => key x
  have hS0 : ∑ᶠ x : Q, f x = 0 := by
    have h2 : (1 - w563351 c a) * ∑ᶠ x : Q, f x = 0 := by rw [sub_mul, one_mul, ← hS, sub_self]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (sub_eq_zero.mp h).symm h1
    · exact h
  unfold w753007
  rw [show (∑ᶠ x : 𝓞 K ⧸ c.modulus, w563351 c (Quotient.out x)) = ∑ᶠ x : Q, f x from rfl, hS0,
    mul_zero]

end w838313

end v648205
