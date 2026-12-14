module
public import P.M52505
public import P.M12999

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w641021 w867590 w439130.V.w159965

namespace w090308
variable {t : ℕ}

theorem v916542 (D : Derivation ℚ (w747048 t) (w747048 t))
    (hD : ∀ a, (w382262 ℚ t).v080867 a 0 (w970381 t) D ∈ (algebraMap ℚ (w747048 t)).range)
    (l : Fin (t + t + 1)) : ∃ q : ℚ, D (w970381 t l) = algebraMap ℚ _ q * w970381 t l := by
  have w107972 : ∀ a, ∃ c : ℚ, D (w146250 t a : w747048 t) = algebraMap ℚ _ c * w146250 t a := by
    intro a
    obtain ⟨c, hc⟩ := hD a
    rw [w970381, w765397] at hc
    refine ⟨c, ?_⟩
    rw [hc, mul_comm _ (D _), mul_assoc, inv_mul_cancel₀ (w146250 t a).ne_zero, mul_one]
  rcases w327419 l with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨0, by simp [w970381]⟩
  · obtain ⟨c, hc⟩ := w107972 a
    exact ⟨c, by simpa only [w970381, w160277] using hc⟩
  · obtain ⟨c, hc⟩ := w107972 a
    refine ⟨-c, ?_⟩
    have h0 := (w146250 t a).ne_zero
    simp only [w970381, w784097]
    rw [Derivation.leibniz_inv, hc, smul_eq_mul, map_neg]
    field_simp

theorem w756886 (l : Fin (t + t + 1)) : w970381 t l ≠ 0 := by
  rcases w327419 l with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    simp [w970381, (w146250 t _).ne_zero]

end w090308

open w090308 in
theorem w154162 (t : ℕ) : (w382262 ℚ t).w048032 0 (w970381 t) := by
  intro D hD b l
  obtain ⟨p, hp⟩ := v916542 D hD l
  obtain ⟨q, hq⟩ := v916542 D hD b
  have hb := w756886 (t := t) b
  have key : D (w970381 t l / w970381 t b) =
      algebraMap ℚ _ (p - q) * (w970381 t l / w970381 t b) := by
    rw [Derivation.leibniz_div, hp, hq, map_sub]
    simp only [smul_eq_mul]
    field_simp
  rw [key]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨l, rfl⟩)

end w387988.w430892
