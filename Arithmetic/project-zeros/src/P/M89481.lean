module

public import P.M82095
public import P.M64080
public import P.M17202

@[expose] public section

namespace w920300

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem v478720.w026407 (D : v478720 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    1 / (2 * Real.pi) * ∫ t : ℝ, D.w327473 σ ξ h (2 + t * I) =
      w519685 ξ h 1 / Fintype.card G +
        1 / (2 * Real.pi) * ∫ t : ℝ, D.w327473 σ ξ h (3 / 5 + t * I) := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set c : ℂ := w519685 ξ h 1 / Fintype.card G with hc
  have w167635 : ∀ s : ℂ, s ≠ 1 → s + 1 ≠ 0 → D.w327473 σ ξ h s =
      w450216.w720025 D σ ξ h s + c * ((2 : ℂ) / ((s - 1) * (s + 1))) := by
    intro s hs1 w344415
    have w497691 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    unfold v478720.w327473 w450216.w720025
    rw [dslope_of_ne _ hs1, slope_def_field]
    rw [hc]
    norm_num
    field_simp
    ring
  have w706694 : ∀ x : ℝ, x ≠ 1 → x ≠ -1 → ∀ t : ℝ, D.w327473 σ ξ h (x + t * I) =
      w450216.w720025 D σ ξ h (x + t * I) + c * ((2 : ℂ) / ((x + t * I - 1) * (x + t * I + 1))) := by
    intro x hx1 hx2 t
    refine w167635 _ (fun e => hx1 ?_) (fun e => hx2 ?_)
    · have := congrArg Complex.re e
      simpa using this
    · have := congrArg Complex.re e
      simp at this
      linarith
  obtain ⟨hM2, w193390, hM⟩ := w450216.w410544
  obtain ⟨w775326, w942408, hH⟩ := w450216.w709230 D σ hξ hh
  have e2 : ∫ t : ℝ, D.w327473 σ ξ h (2 + t * I) =
      (∫ t : ℝ, w450216.w720025 D σ ξ h (2 + t * I)) +
        c * ∫ t : ℝ, (2 : ℂ) / ((2 + t * I - 1) * (2 + t * I + 1)) := by
    rw [← integral_const_mul, ← integral_add w775326 (hM2.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := w706694 2 (by norm_num) (by norm_num) t
    push_cast at this
    exact this
  have w736609 : ∫ t : ℝ, D.w327473 σ ξ h (3 / 5 + t * I) =
      (∫ t : ℝ, w450216.w720025 D σ ξ h (3 / 5 + t * I)) +
        c * ∫ t : ℝ, (2 : ℂ) / ((3 / 5 + t * I - 1) * (3 / 5 + t * I + 1)) := by
    rw [← integral_const_mul, ← integral_add w942408 (w193390.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := w706694 (3 / 5) (by norm_num) (by norm_num) t
    push_cast at this
    exact this
  rw [e2, w736609, hH]
  linear_combination c * hM

end w920300
