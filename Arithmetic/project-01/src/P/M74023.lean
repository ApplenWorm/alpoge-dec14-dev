import P.M71641

namespace v790910

open NumberField w217432
variable {K : w870640}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [Group Γ] {ρ : Representation R (v419327 K) M} {ρ' : Representation R (v419327 K) M'}
  {e : M →+ M' →+ Additive w340002ˣ} {i : Γ →* v419327 K}
variable [NumberField K] [Finite M] {w : w793557 K} {E : v200799 w}

theorem w613759 {N : Subgroup (v419327 K)} (ho : w876925 N) :
    {w : w793557 K | ∃ g, w827422 w g ∧ g ∉ N}.Finite :=
  w600746.w613759 ho

end

end v790910
