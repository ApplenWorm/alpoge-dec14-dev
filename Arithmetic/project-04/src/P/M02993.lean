module
public import P.M47859
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

theorem w454846 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    {Y C : ℝ} (hY : 0 < Y) (hB : ∃ B, ∀ ζ : ℍ, Y ≤ ζ.im → ‖F ζ‖ ≤ B)
    (hC : ∀ x : ℝ, ‖F (ofComplex (x + Y * I))‖ ≤ C) {ζ : ℍ} (hζ : Y ≤ ζ.im) : ‖F ζ‖ ≤ C := by
  obtain ⟨B, hB⟩ := hB
  have hd : DifferentiableOn ℂ (F ∘ ofComplex) {z | 0 < z.im} := mdifferentiable_iff.mp hF
  set H : ℂ → ℂ := fun w ↦ F (ofComplex (I * w + Y * I)) with hH
  have w405492 : ∀ w : ℂ, (I * w + Y * I).im = w.re + Y := fun w ↦ by simp
  have w830699 : DifferentiableOn ℂ H {w | 0 ≤ w.re} := by
    intro w hw
    have hpos : 0 < (I * w + Y * I).im := by rw [w405492]; exact add_pos_of_nonneg_of_pos hw hY
    have h1 : DifferentiableAt ℂ (F ∘ ofComplex) (I * w + Y * I) :=
      hd.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hpos)
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ I * w + Y * I) w := by fun_prop
    exact (h1.comp w h2).differentiableWithinAt
  have w005232 : closure {w : ℂ | 0 < w.re} ⊆ {w | 0 ≤ w.re} :=
    closure_minimal (Set.ofPred_subset_ofPred.2 fun _ hw ↦ hw.le)
      (isClosed_le continuous_const Complex.continuous_re)
  have w134881 : DiffContOnCl ℂ H {w | 0 < w.re} := (w830699.mono w005232).diffContOnCl
  have w700477 : ∀ w : ℂ, 0 ≤ w.re → ‖H w‖ ≤ B := by
    intro w hw
    have hpos : 0 < (I * w + Y * I).im := by rw [w405492]; exact add_pos_of_nonneg_of_pos hw hY
    apply hB
    rw [ofComplex_apply_of_im_pos hpos]
    change Y ≤ (I * w + Y * I).im
    rw [w405492]
    linarith
  have w354342 : ∃ c < (2 : ℝ), ∃ B' : ℝ,
      H =O[Bornology.cobounded ℂ ⊓ Filter.principal {w : ℂ | 0 < w.re}]
        fun w ↦ Real.exp (B' * ‖w‖ ^ c) := by
    refine ⟨0, two_pos, 0, Asymptotics.IsBigO.of_bound B ?_⟩
    refine Filter.eventually_inf_principal.2 (Filter.Eventually.of_forall fun w hw ↦ ?_)
    simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
    exact w700477 w (le_of_lt hw)
  have w795422 : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop fun x : ℝ ↦ ‖H x‖ :=
    Filter.isBoundedUnder_of_eventually_le
      (Filter.eventually_atTop.2 ⟨0, fun x hx ↦ w700477 x (by simpa using hx)⟩)
  have w588651 : ∀ x : ℝ, ‖H (x * I)‖ ≤ C := by
    intro x
    have hx : I * ((x : ℂ) * I) + Y * I = ((-x : ℝ) : ℂ) + Y * I := by
      push_cast
      linear_combination (x : ℂ) * I_sq
    simp only [hH]
    rw [hx]
    exact hC (-x)
  have key := PhragmenLindelof.right_half_plane_of_bounded_on_real w134881 w354342 w795422 w588651
    (z := -I * (ζ : ℂ) - Y) (by simp; linarith [hζ])
  have hz : I * (-I * (ζ : ℂ) - Y) + Y * I = ζ := by
    rw [coe_I]
    linear_combination (-(ζ : ℂ)) * Complex.I_sq
  simp only [hH] at key
  rwa [hz, ofComplex_apply] at key

end UpperHalfPlane

