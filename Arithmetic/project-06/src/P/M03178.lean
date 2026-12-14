module
public import P.M37826

@[expose] public section

namespace w387988

variable {F : Type} [Field F] [CharZero F]

theorem w840223 {x : AlgebraicClosure F}
    (hx : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, g x = x) :
    x ∈ (algebraMap F (AlgebraicClosure F)).range :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx

theorem w521110 {p : Polynomial (AlgebraicClosure F)}
    (hp : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      p.map (g : AlgebraicClosure F →+* AlgebraicClosure F) = p) :
    ∃ q : Polynomial F, q.map (algebraMap F (AlgebraicClosure F)) = p := by
  refine (Polynomial.lifts_iff_set_range p).mp ((Polynomial.lifts_iff_coeff_lifts p).mpr fun n ↦ ?_)
  refine w840223 fun g ↦ ?_
  simpa using congrArg (Polynomial.coeff · n) (hp g)

end w387988
