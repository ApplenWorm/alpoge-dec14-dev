module
public import P.M53298
import P.M44843

@[expose] public section

noncomputable section
namespace w387988.w430892.w515944.v249888
open NumberField Height

private theorem w864021 {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {x : F} (hx : x ≠ 0) (h : w x ≠ 1) :
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ Real.posLog (w x) + Real.posLog (w x⁻¹) := by
  have h₁ : Real.log (w x) ≤ Real.posLog (w x) := le_max_right _ _
  have h₂ : -Real.log (w x) ≤ Real.posLog (w x⁻¹) := by
    rw [map_inv₀, ← Real.log_inv]
    exact le_max_right _ _
  have h₃ : 0 ≤ Real.posLog (w x) := Real.posLog_nonneg
  have h₄ : 0 ≤ Real.posLog (w x⁻¹) := Real.posLog_nonneg
  rcases h.lt_or_gt with hlt | hgt
  · have := w387988.w607049.w618655.v803488.w180173 w hx hlt
    linarith
  · have := w387988.w607049.w618655.v803488.w659212 w hgt
    linarith

private theorem w709980 {F : Type} [Field F] [NumberField F] (y : F) :
    ∑ᶠ w : FinitePlace F, Real.posLog (w y) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v y) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  linarith

open Classical in
theorem w666461 {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J] (x : J → F)
    (hx : ∀ j, x j ≠ 0) :
    {w : FinitePlace F | ∃ j, w (x j) ≠ 1}.Finite ∧
      ∑ᶠ w : FinitePlace F, (if ∃ j, w (x j) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        2 * ∑ j, logHeight₁ (x j) := by
  have hfin : {w : FinitePlace F | ∃ j, w (x j) ≠ 1}.Finite :=
    (Set.finite_iUnion fun j => FinitePlace.hasFiniteMulSupport (hx j)).subset fun w ⟨j, hj⟩ =>
      Set.mem_iUnion.mpr ⟨j, hj⟩
  refine ⟨hfin, ?_⟩
  set g : J → FinitePlace F → ℝ := fun j w => Real.posLog (w (x j)) + Real.posLog (w (x j)⁻¹) with w697879
  have hg : ∀ j, (Function.support (g j)).Finite := fun j =>
    ((w387988.w607049.w618655.v803488.w257126 (x j)).union
      (w387988.w607049.w618655.v803488.w257126 (x j)⁻¹)).subset
      (Function.support_add _ _)
  have hg₀ : ∀ j w, 0 ≤ g j w := fun j w => add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  have hsum : (Function.support fun w => ∑ j, g j w).Finite := by
    refine (Set.finite_iUnion hg).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
    exact hw (Finset.sum_eq_zero fun j _ => h j)
  calc ∑ᶠ w : FinitePlace F, (if ∃ j, w (x j) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      ≤ ∑ᶠ w : FinitePlace F, ∑ j, g j w := by
        refine finsum_le_finsum (hfin.subset fun w hw => ?_) hsum fun w => ?_
        · by_contra h
          exact hw (if_neg h)
        · dsimp only
          split_ifs with h
          · obtain ⟨j₀, w095346⟩ := h
            exact (w864021 w (hx j₀) w095346).trans
              (Finset.single_le_sum (fun j _ => hg₀ j w) (Finset.mem_univ j₀))
          · exact Finset.sum_nonneg fun j _ => hg₀ j w
    _ = ∑ j, ∑ᶠ w : FinitePlace F, g j w := (sum_finsum_comm _ g fun j _ => hg j).symm
    _ ≤ ∑ j, (logHeight₁ (x j) + logHeight₁ (x j)⁻¹) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [w697879, finsum_add_distrib
          (w387988.w607049.w618655.v803488.w257126 (x j))
          (w387988.w607049.w618655.v803488.w257126 (x j)⁻¹)]
        exact add_le_add (w709980 _) (w709980 _)
    _ = 2 * ∑ j, logHeight₁ (x j) := by
        simp only [logHeight₁_inv, ← two_mul, Finset.mul_sum]

end w387988.w430892.w515944.v249888
