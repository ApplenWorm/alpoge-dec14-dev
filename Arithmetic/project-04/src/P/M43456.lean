module
public import P.M04205
public import P.M38860
public import P.M07643

@[expose] public section

namespace w387988

theorem w807306 {F : Type} [Field F] (W : WeierstrassCurve F)
    (hj : ¬ IsIntegral ℤ (w420111 W)) : w182528 W := by
  intro σ L hL α hα
  by_contra hn
  obtain ⟨τ, μ, hμ, w119982⟩ := w487237 L
  have hα' : ∀ ω ∈ (w508455 τ μ hμ).lattice, α * ω ∈ (w508455 τ μ hμ).lattice := by
    rw [← w119982]
    exact hα
  have hint : IsIntegral ℤ (w949631 τ) :=
    w447379 hμ (fun n h => hn ⟨n, h⟩) hα'
  have heq : σ (w420111 W) = w949631 τ := by
    rw [← w107685 hL hμ w119982, w420111, map_div₀, map_pow,
      WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  rw [← heq] at hint
  exact hj ((isIntegral_algHom_iff σ.toIntAlgHom σ.injective).1 hint)

end w387988
