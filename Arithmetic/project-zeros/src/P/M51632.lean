module

public import P.M82919
public import P.M41277
public import P.M79029
public import P.M84816
public import P.M98670
public import P.M87040

@[expose] public section

namespace w920300

open NumberField IsDedekindDomain

noncomputable section

open scoped Classical in
def w684373 {H : Type*} [Group H] (ψ : H →* ℂˣ) : ℕ :=
  if ψ = 1 then 1 else 0

def w254530 {G : Type*} [Group G] [Fintype G] (χ : G → ℂ) : Prop :=
  ∀ θ : G → ℂ, w959766 θ → 0 ≤ (∑ g, θ g * χ g).re

end

end w920300
