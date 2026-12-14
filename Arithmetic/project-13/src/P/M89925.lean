import P.M49103
import P.M35199
import P.M38318

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def w707803 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → v129527 (w080701.w702044 p) fun _ : ι => n) (j : ℕ) :
        Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : ι => n) :=
  w271546 p _ _ 1 k ⊓ w271546 p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ w783971 p _ n k r ⊔ null p _ n k r τ γ U j) * w271546 p _ _ 1 k
end

end w439130.w949381
