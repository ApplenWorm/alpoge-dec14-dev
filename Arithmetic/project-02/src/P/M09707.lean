import P.M70313
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w346247 : w186577 := by
  intro w819823 w886819 L Ω K _ _ _ _ _ t x ht hx B hB D hD
  obtain ⟨hff, -, hfH, -, -⟩ := w819823 L Ω K t x ht hx B hB
  have s1 : B D (v892529 K t) = 0 := by rw [hB.symm]; exact hD
  have s2 : B (v510590 K ({1, x} : Finset K)) (v892529 K t) = 1 := by rw [hB.symm]; exact hfH
  have w624511 : B D (v510590 K ({1, x} : Finset K)) = B (v510590 K ({1, x} : Finset K)) D := hB.symm _ _
  by_contra hn
  push Not at hn
  have hc1 : (0 : ℝ) < min 1 (B D D / (|B (v510590 K ({1, x} : Finset K)) (v510590 K ({1, x} : Finset K))| + 1)) :=
    lt_min one_pos (div_pos hn (by positivity))
  obtain ⟨de, w486942, w892354⟩ := exists_rat_btwn hc1
  have w579870 : (0 : ℝ) < de := w486942
  have w110546 : (de : ℝ) ≤ 1 := (w892354.trans_le (min_le_left _ _)).le
  have w469865 : (de : ℝ) < B D D / (|B (v510590 K ({1, x} : Finset K)) (v510590 K ({1, x} : Finset K))| + 1) :=
    w892354.trans_le (min_le_right _ _)
  set a := B D D with ha
  set b := B (v510590 K ({1, x} : Finset K)) D with hb
  set c := B (v510590 K ({1, x} : Finset K)) (v510590 K ({1, x} : Finset K)) with hc
  have w999239 : (de : ℝ) * (|c| + 1) < a := by rwa [lt_div_iff₀ (by positivity)] at w469865
  have key : (de : ℝ) ^ 2 * c < a := by
    have h1 : (de : ℝ) ^ 2 * c ≤ de ^ 2 * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)
    have h2 : (de : ℝ) ^ 2 * |c| ≤ de * |c| := by
      have : (de : ℝ) ^ 2 ≤ de := by nlinarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg c)
    nlinarith [abs_nonneg c]
  have hint : b + de * c < a / (2 * de) + b + de * c / 2 := by
    have : de * c / 2 < a / (2 * de) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨T, w857782, w944431⟩ := exists_rat_btwn hint
  have w188036 : ∀ E, B (D + de • v510590 K ({1, x} : Finset K) - T • v892529 K t) E =
      B D E + de * B (v510590 K ({1, x} : Finset K)) E - T * B (v892529 K t) E := fun E => by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Rat.smul_def]
  have w482264 : ∀ E, B E (D + de • v510590 K ({1, x} : Finset K) - T • v892529 K t) =
      B E D + de * B E (v510590 K ({1, x} : Finset K)) - T * B E (v892529 K t) := fun E => by
    simp only [map_add, map_sub, map_smul, Rat.smul_def]
  have hfP : B (v892529 K t) (D + de • v510590 K ({1, x} : Finset K) - T • v892529 K t) = de := by
    rw [w482264, hD, hfH, hff]; ring
  have w767865 : B (v510590 K ({1, x} : Finset K)) (D + de • v510590 K ({1, x} : Finset K) - T • v892529 K t) = b + de * c - T := by
    rw [w482264, s2]; ring
  have w717890 : B (D + de • v510590 K ({1, x} : Finset K) - T • v892529 K t) (D + de • v510590 K ({1, x} : Finset K) - T • v892529 K t) =
      a + 2 * de * b + de ^ 2 * c - 2 * de * T := by
    rw [w188036, w482264, w482264, w482264, hff, hfH, s1, s2, w624511, hD]; ring
  have e2 : 2 * (de : ℝ) * (a / (2 * de) + b + de * c / 2) = a + 2 * de * b + de ^ 2 * c := by
    field_simp
  have hE := w886819 L Ω K t x ht hx B hB _ (by rw [w717890]; nlinarith) (by rw [hfP]; exact w579870)
  have := w613959 hB (w556082 x) hE
  rw [w767865] at this
  linarith

end w439130.w893729.w657597
