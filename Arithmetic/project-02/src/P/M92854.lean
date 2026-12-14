module
public import P.M48503
public import P.M52624
public import P.M88948

@[expose] public section

noncomputable section
namespace w387988.w430892.w668010
open NumberField

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem w023228 (ω : w473788 ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (w884877 : z o ≠ 0) :
    ∃ V : Finset (FinitePlace F), ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) ≤ ω.w166049 z ∧
      ∀ u ∉ V, w142145 ω.Λ u fun l => z l / z o := by
  obtain ⟨T, hT, hs⟩ := w842550.w455671 ω z ho w884877 1 one_pos
  refine ⟨T, ?_, fun u hu => (hT u hu).2⟩
  simpa using hs

theorem w522358 (ω : w473788 ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    0 ≤ ω.w166049 z := by
  exact finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem w392457 (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

end w387988.w430892.w668010
