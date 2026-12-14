module

public import P.M82919

@[expose] public section

namespace w920300

open NumberField IsDedekindDomain

noncomputable section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]

variable (M) in
def w701386 (ρ : Representation ℂ Gal(L/K) V) : Gal(M/ℚ) → ℂ :=
  w376962 (w229611 K M) (w303974 fun g : Gal(M/K) => w682963 ρ (AlgEquiv.restrictNormalHom L g))

end

end w920300
