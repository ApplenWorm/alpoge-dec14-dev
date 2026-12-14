import Mathlib
import P.M33870
import P.M00242

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem w883643 {f : (Ideal (𝓞 K))⁰ → ℂ} (hf : Summable f) :
    ∑' I, f I = ∑ C : ClassGroup (𝓞 K),
      ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C}, f I := by
  classical
  let e : (Σ C : ClassGroup (𝓞 K), {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C}) ≃
      (Ideal (𝓞 K))⁰ := Equiv.sigmaFiberEquiv (fun I => ClassGroup.mk0 I)
  have hs : Summable fun p => f (e p) := (e.summable_iff).mpr hf
  have h1 : ∀ C : ClassGroup (𝓞 K),
      Summable fun I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} => f I :=
    fun C => hf.comp_injective Subtype.val_injective
  rw [← e.tsum_eq, Summable.tsum_sigma' h1 hs, tsum_fintype]
  rfl

end w838313

end v648205
