import P.M50822
import P.M32013

noncomputable section
namespace w439130.w906888
open NumberField Module
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem w275623 (x z : 𝓞 F) (hx : x ≠ 0)
    (hI : (Ideal.absNorm (Ideal.span {z, x}) : ℝ) ≤ (3 * w640820 F) ^ finrank ℚ F) :
    ∃ m₀ u₁ w188269 : 𝓞 F, m₀ ≠ 0 ∧ m₀ = u₁ * x + w188269 * z ∧
      ∀ w : InfinitePlace F, w (m₀ : F) ≤ 9 * w640820 F ^ 2 ∧ w (w188269 : F) ≤ w640820 F * w (x : F) := by
  classical
  have hμ : 0 < w640820 F := lt_of_lt_of_le two_pos w643381
  have hI0 : Ideal.span {z, x} ≠ ⊥ := by
    intro h0; rw [Ideal.span_eq_bot] at h0; exact hx (h0 x (by simp))
  have w384548 : (Ideal.span {z, x} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hI0
  obtain ⟨u, hu, hb⟩ := w913053 F (Ideal.span {z, x} : FractionalIdeal (𝓞 F)⁰ F) (fun _ => 3 * w640820 F)
    w384548 (fun _ => by positivity) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
      push_cast; exact hI)
  obtain ⟨m₀, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hm0 : m₀ ≠ 0 := by
    intro h0
    obtain ⟨h1, -⟩ := hb (Classical.arbitrary _)
    rw [h0] at h1
    simp at h1
    nlinarith
  obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.1 hm
  obtain ⟨c, w351557⟩ := w021529 F c₁ x hx
  refine ⟨m₀, c₂ + c * z, c₁ - c * x, hm0, by rw [← hc]; ring, fun w => ⟨?_, w351557 w⟩⟩
  have := (hb w).2
  have e : (3 * w640820 F * (3 * w640820 F)) = 9 * w640820 F ^ 2 := by ring
  rw [e] at this
  exact this

end w439130.w906888
