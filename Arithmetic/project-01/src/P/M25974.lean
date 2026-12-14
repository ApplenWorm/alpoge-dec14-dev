import Mathlib

noncomputable section

namespace w675311.G.w570648

variable {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R]

open IntermediateField

theorem v072991 {z : Fin n → R} (tb : IsTranscendenceBasis K z) {s : Set R} (h : ∀ a, a ∈ adjoin K s) :
    ∃ z' : Fin n → R, IsTranscendenceBasis K z' ∧ ∀ k, z' k ∈ s := by
  have : Algebra.IsAlgebraic (Algebra.adjoin K s) R :=
    isAlgebraic_adjoin_iff_top.1 ⟨fun a => isAlgebraic_algebraMap (⟨a, h a⟩ : adjoin K s)⟩
  obtain ⟨t, w684822, b⟩ := exists_isTranscendenceBasis_subset (R := K) s
  obtain ⟨e⟩ := Cardinal.eq.1 (tb.cardinalMk_eq b)
  exact ⟨_, (isTranscendenceBasis_equiv e).2 b, fun k => w684822 (e k).2⟩

theorem v164908 {x : Fin N → R} (h : adjoin K {w | ∃ i j, w = x i / x j} = ⊤) {a : R} (t : Transcendental K a) : x ≠ 0 :=
  fun x0 => by
    have b : a ∈ (⊥ : IntermediateField K R) := by
      refine h.ge.trans (adjoin_le_iff.2 ?_) trivial
      rintro _ ⟨i, j, rfl⟩
      simp [x0]
    obtain ⟨c, rfl⟩ := mem_bot.1 b
    exact t (isAlgebraic_algebraMap c)

theorem v122109 {a : R} (a0 : a ≠ 0) : (⊤ : ValuationSubring R).valuation a = 1 :=
  le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 trivial) (by
    have := (ValuationSubring.valuation_le_one_iff ⊤ a⁻¹).2 trivial
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 a0)] at this)

theorem all {x : Fin N → R} (h : adjoin K {w | ∃ i j, w = x i / x j} = ⊤) (B : Subalgebra K R)
    (d : ∀ a ∈ B, (⊤ : ValuationSubring R).valuation a = 1 → a⁻¹ ∈ B) (k : ∀ l, x l ≠ 0 → ∀ j, x j / x l ∈ B) (a : R) :
    a ∈ B := by
  refine h.ge.trans (adjoin_le_iff (T := B.toIntermediateField fun a m => ?_).2 ?_) trivial
  · by_cases a0 : a = 0
    · rw [a0, inv_zero]
      exact B.zero_mem
    · exact d a m (v122109 a0)
  · rintro _ ⟨i, j, rfl⟩
    by_cases w271445 : x j = 0
    · rw [w271445, div_zero]
      exact B.zero_mem
    · exact k j w271445 i

theorem w683317 {g a c j : R} {m : ℕ} (c0 : c ≠ 0) (h : g = a * (c * j) ^ m) : g / c ^ m = a * j ^ m := by
  rw [h, mul_pow]
  field_simp

end w675311.G.w570648
