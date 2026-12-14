import P.M93374

namespace w217432

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def v499093 (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def w589644.w334899 (A : w589644 F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) : Prop :=
  ∀ ψ ∈ v050344 (Set.range i), v499093 e 1 ψ → ∀ P : A.w703009 i, P ^ N = 1 → w492574 ψ P P

end

def w986618 : Prop :=
  ∀ (M : w870640) [NumberField M] (A : w589644 M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : w340002 →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p → A.w334899 (algebraMap M w340002) e N

end w217432
