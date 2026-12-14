module
public import P.M95983

@[expose] public section

noncomputable section
namespace w439130.w056610.w752253

theorem w809607 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (O : ValuationSubring K)
    (y : ι → K) (hA : ∀ a ∈ Algebra.adjoin ℚ (Set.range y), a ∈ O) {w s : K}
    (hs : s ∈ Algebra.adjoin ℚ (Set.range y)) (hs₁ : O.valuation s = 1)
    (w221939 : s * w ∈ Algebra.adjoin ℚ (Set.range y)) (hw : O.valuation w = 1) :
    ∃ c : ι → K, (∀ l, c l ∈ O) ∧ ∀ D : Derivation ℚ K K, D w / w = ∑ l, c l * D (y l) := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs₁
  obtain ⟨a, w772803, ha⟩ := w374625 y w221939
  obtain ⟨b, w203463, hb⟩ := w374625 y hs
  have w322930 : w ∈ O := (O.valuation_le_one_iff w).mp hw.le
  have hinv : (s * w)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_mul, hs₁, hw]
    simp
  refine ⟨fun l => (a l - w * b l) * (s * w)⁻¹,
    fun l => mul_mem (sub_mem (hA _ (w772803 l)) (mul_mem w322930 (hA _ (w203463 l)))) hinv, fun D => ?_⟩
  have hD : D (s * w) = s * D w + w * D s := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hsum : ∑ l, (a l - w * b l) * (s * w)⁻¹ * D (y l) =
      (∑ l, a l * D (y l) - w * ∑ l, b l * D (y l)) * (s * w)⁻¹ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hsum, ← ha D, ← hb D, hD]
  field_simp
  ring

end w439130.w056610.w752253
