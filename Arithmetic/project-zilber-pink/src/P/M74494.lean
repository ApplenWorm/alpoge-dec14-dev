module
public import P.M28129
public import P.M83406
public import P.M94130
public import P.M64625
public import P.M35098
public import P.M07097

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701
namespace w888500
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w659631 : ∃ c : ℝ, ∀ {k : ℕ} (E : h.w555175 k), E.w932892 (0, 1) →
    h.v319926 (E.v892529 (0, 1)) ≤ ∑ v, h.v319926 (E.z v) + c * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * (E.w492462 + 1)) := by
  obtain ⟨c₁, hc₁, w424931⟩ := w096423.w598447 h
  obtain ⟨c₂, hc₂, htop⟩ := w492705.w035504 h
  refine ⟨c₂ + 8 * c₁, fun {k} E h₀ => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.w492462 + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have w221876 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  have hA : 2 * ((E.w492462 : ℝ) + 1) ≤ 2 * E.H * (E.w492462 + 1) := by nlinarith
  have hB : (0 : ℝ) ≤ 2 * ((E.w492462 : ℝ) + 1) := by positivity
  have hsq := pow_le_pow_left₀ hB hA 2
  have hsum : h.v319926 (E.v892529 (0, 1)) =
      ∑ j ∈ Finset.range (2 * E.w492462), -h.w445346 ((E.w915440 (j + 1)).map (w904492.w781849 ((0 : L), (1 : L)) (j + 1))) := by
    have h1 := w696189.w687468 h E h₀.1
    rw [w904492.v999155.w775319 E.tov999155 h₀] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [w982506.w423134 E.tov999155 h₀ j]
  have h0 : h.w445346 (E.w915440 0) = 0 := by
    have : E.w915440 0 = ⊤ := Subtype.ext (Subsingleton.elim _ _)
    rw [this]
    exact Ext.w415814 h.toExt
  have w220495 : ∀ j ∈ Finset.range (2 * E.w492462),
      -h.w445346 ((E.w915440 (j + 1)).map (w904492.w781849 ((0 : L), (1 : L)) (j + 1))) ≤
        (h.w445346 (E.w915440 j) - h.w445346 (E.w915440 (j + 1))) + c₁ * (2 * (E.w492462 : ℝ)) * (2 * X) := by
    intro j hj
    have hj' : j + 1 ≤ 2 * E.w492462 := Finset.mem_range.1 hj
    have w627974 : (j : ℝ) + 1 ≤ 2 * (E.w492462 : ℝ) := by exact_mod_cast hj'
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hpos : 0 < 2 * ((j : ℝ) + 1) := by positivity
    have w463900 : Real.log (2 * ((j : ℝ) + 1)) ≤ 2 * X := by
      calc Real.log (2 * ((j : ℝ) + 1)) ≤ Real.log ((2 * E.H * (E.w492462 + 1)) ^ 2) :=
            Real.log_le_log hpos (by nlinarith)
        _ = 2 * X := by rw [Real.log_pow, hX]; push_cast; ring
    have w308160 : 0 ≤ Real.log (2 * ((j : ℝ) + 1)) := Real.log_nonneg (by linarith)
    have hm : c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1)) ≤ c₁ * (2 * (E.w492462 : ℝ)) * (2 * X) := by
      have hmm := mul_le_mul w627974 w463900 w308160 (by positivity)
      calc c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))
          = c₁ * (((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))) := by ring
        _ ≤ c₁ * ((2 * (E.w492462 : ℝ)) * (2 * X)) := mul_le_mul_of_nonneg_left hmm hc₁
        _ = c₁ * (2 * (E.w492462 : ℝ)) * (2 * X) := by ring
    have hs := w424931 E h₀ j
    linarith
  have w427663 : ∑ j ∈ Finset.range (2 * E.w492462), (h.w445346 (E.w915440 j) - h.w445346 (E.w915440 (j + 1))) =
      h.w445346 (E.w915440 0) - h.w445346 (E.w915440 (2 * E.w492462)) :=
    Finset.sum_range_sub' (fun j => h.w445346 (E.w915440 j)) _
  have hle := Finset.sum_le_sum w220495
  rw [Finset.sum_add_distrib, w427663, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h0] at hle
  have hcast : ((2 * E.w492462 : ℕ) : ℝ) = 2 * (E.w492462 : ℝ) := by push_cast; ring
  rw [hcast] at hle
  have ht := htop E
  have e1 : 2 * (E.w492462 : ℝ) * (c₁ * (2 * (E.w492462 : ℝ)) * (2 * X)) = 8 * c₁ * ((E.w492462 : ℝ) ^ 2 * X) := by ring
  have e2 : (c₂ + 8 * c₁) * (E.w492462 : ℝ) ^ 2 * X = c₂ * ((E.w492462 : ℝ) ^ 2 * X) + 8 * c₁ * ((E.w492462 : ℝ) ^ 2 * X) := by
    ring
  have w694113 : c₂ * (E.w492462 : ℝ) ^ 2 * X = c₂ * ((E.w492462 : ℝ) ^ 2 * X) := by ring
  rw [hsum, e2]
  rw [e1] at hle
  rw [w694113] at ht
  linarith

end w888500
end w883580.Field
