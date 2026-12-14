module

public import P.M24973
public import P.M09522
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace w920300.w426935

open Complex MeasureTheory w920300.w637037

theorem w161352 {G : Type*} [Group G] [Fintype G] {T : ℝ} (hT : 0 < T)
    {F : G → ℝ → ℝ} (hF : w553128 T F) (σ : G) (c : ℝ) :
    Integrable fun t : ℝ => w996487 T F σ (c + t * I) := by
  have hbound : ∀ τ, ∃ M, ∀ u ∈ Set.Icc 0 T, |F τ u| ≤ M := fun τ => by
    obtain ⟨_, hbv, _⟩ := hF τ
    refine ⟨|F τ 0| + (eVariationOn (F τ) (Set.Icc 0 T)).toReal, fun u hu => ?_⟩
    have h := hbv.dist_le hu ⟨le_rfl, hT.le⟩
    rw [Real.dist_eq] at h
    have h' := abs_sub_abs_le_abs_sub (F τ u) (F τ 0)
    linarith
  have w220495 : ∀ τ, Integrable fun t : ℝ =>
      w293982 T (F (σ * τ)) (c + t * I) * w293982 T (F τ) (-(c + t * I)) := by
    intro τ
    obtain ⟨hm1, w859850, _⟩ := hF (σ * τ)
    obtain ⟨w304552, w526211, _⟩ := hF τ
    obtain ⟨w064955, hM1⟩ := hbound (σ * τ)
    obtain ⟨M2, hM2⟩ := hbound τ
    have w110546 := (w935433 hT.le hm1 hM1).continuous
    have w469865 := (w935433 hT.le w304552 hM2).continuous
    obtain ⟨C1, w821773⟩ := w633114 hT hm1 w859850 c c
    obtain ⟨w171972, w221389⟩ := w633114 hT w304552 w526211 (-c) (-c)
    have hcont : Continuous fun t : ℝ =>
        w293982 T (F (σ * τ)) (c + t * I) * w293982 T (F τ) (-(c + t * I)) := by
      fun_prop
    refine ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2)
      (by norm_num [Module.finrank_self])).const_mul (C1 * w171972)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have h1 := w821773 c t le_rfl le_rfl
    have h2 := w221389 (-c) (-t) le_rfl le_rfl
    have hneg : -((c : ℂ) + t * I) = ((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [abs_neg] at h2
    rw [norm_mul, Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, hneg]
    have hpos : 0 < 1 + |t| := by positivity
    calc ‖w293982 T (F (σ * τ)) (c + t * I)‖ * ‖w293982 T (F τ) (↑(-c) + ↑(-t) * I)‖
        ≤ C1 / (1 + |t|) * (w171972 / (1 + |t|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = C1 * w171972 * ((1 + |t|) ^ 2)⁻¹ := by field_simp
  simp only [w996487]
  exact integrable_finset_sum _ fun τ _ => w220495 τ

end w920300.w426935
