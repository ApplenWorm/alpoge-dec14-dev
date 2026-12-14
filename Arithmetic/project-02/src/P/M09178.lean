module
public import P.M69270

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open MvPolynomial

def w967475 {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} {w316707 : Type}
    {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ) (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) {ι : Type} {T : Finset ι} (v : T → ι → F) (w972207 : Fin (r + 1) → ι) {n : ℕ}
    (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) : F :=
  (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * v (ν s) (w972207 l)).det

end w387988.w607049.w782690
