module
public import P.M05031

@[expose] public section

namespace w387988

open PowerSeries

theorem w974622 : w579159 := by
  intro w511009 w335059 w660299 K _ _ p j₀ a b l θ T x₁ w777010 hp w729210 hπ hT h₁ hₗ w836948
  obtain ⟨φ, hφ⟩ := w511009 K p j₀ a b l θ T x₁ w777010 hp w729210 hπ hT h₁ hₗ w836948
  exact ⟨coeff 1 φ, φ, w335059 K p j₀ a b l θ T x₁ w777010 φ hp w729210 hπ hT h₁ hₗ w836948 hφ,
    w660299 K p j₀ a b l θ T x₁ w777010 φ hp w729210 hπ hT h₁ hₗ w836948 hφ, hφ.2⟩

end w387988
