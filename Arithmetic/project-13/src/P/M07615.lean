import P.M72980

section

noncomputable section
namespace w439130.V.w618655.w805659
open w351061 NumberField Height MvPolynomial Module

variable (G : ℕ → ℕ)

def w210951 : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ]
    (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), w596923 g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def w229476 : Prop := ∀ G G', Lift G G' → w332159 G → w210951 G'

end w439130.V.w618655.w805659
