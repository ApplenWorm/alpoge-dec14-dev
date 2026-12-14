import Mathlib
import P.M33870
import P.M00242

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem w629352 (𝔪 : Ideal (𝓞 K)) (w944744 : 𝔪 ≠ ⊥) (C : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = C ∧ IsCoprime (J : Ideal (𝓞 K)) 𝔪 := by
  classical
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective C⁻¹
  have hI0 : (I : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero I
  by_cases htop : 𝔪 = ⊤
  · obtain ⟨J, w513829⟩ := ClassGroup.mk0_surjective C
    refine ⟨J, w513829, ?_⟩
    rw [htop, Ideal.isCoprime_iff_sup_eq]
    exact sup_top_eq _
  have hle : (I : Ideal (𝓞 K)) * 𝔪 ≤ I := by
    simpa [mul_comm] using Ideal.mul_le_left (I := (I : Ideal (𝓞 K))) (J := 𝔪)
  have w713276 : (I : Ideal (𝓞 K)) * 𝔪 ≠ 0 := mul_ne_zero hI0 (by simpa using w944744)
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq hle w713276
  have haI : Ideal.span {a} ≤ (I : Ideal (𝓞 K)) := ha ▸ le_sup_right
  obtain ⟨J', hJ'⟩ := Ideal.dvd_iff_le.mpr haI
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq] at ha
    apply htop
    have : (I : Ideal (𝓞 K)) * 𝔪 = (I : Ideal (𝓞 K)) * ⊤ := by rw [Ideal.mul_top, ha]
    exact mul_left_cancel₀ hI0 this
  have w915102 : J' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at hJ'
    exact ha0 hJ'
  refine ⟨⟨J', mem_nonZeroDivisors_of_ne_zero w915102⟩, ?_, ?_⟩
  · have h1 : ClassGroup.mk0 (⟨J', mem_nonZeroDivisors_of_ne_zero w915102⟩ : (Ideal (𝓞 K))⁰) =
        (ClassGroup.mk0 I)⁻¹ := by
      rw [ClassGroup.mk0_eq_mk0_inv_iff]
      exact ⟨a, ha0, by rw [hJ', mul_comm]⟩
    rw [h1, hI, inv_inv]
  · rw [Ideal.isCoprime_iff_sup_eq]
    have h2 : (I : Ideal (𝓞 K)) * (𝔪 ⊔ J') = (I : Ideal (𝓞 K)) * ⊤ := by
      rw [Ideal.mul_sup, ← hJ', ha, Ideal.mul_top]
    rw [sup_comm]
    exact mul_left_cancel₀ hI0 h2

end w838313

end v648205
