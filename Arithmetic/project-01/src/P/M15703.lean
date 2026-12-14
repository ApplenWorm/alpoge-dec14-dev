import P.M96989
import P.M15872
set_option autoImplicit false

namespace w456828.C.w193593
open MvPolynomial w439130.V.w618655
open Fintype (card)

section
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem w180293 (h : g ≤ g') (p : v992012 g P) : v992012 g' P := (w283160 σ σ g g' P P).1 h p
theorem w384365 : v992012 g (0 : MvPolynomial σ ℤ) := (w283160 σ σ g g 0 0).2.1
theorem w727740 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := (w283160 σ σ 0 0 0 0).2.2.1 i
theorem w313180 : v992012 0 (1 : MvPolynomial σ ℤ) := (w283160 σ σ 0 0 0 0).2.2.2.1 1 le_rfl
theorem w670820 (p : v992012 g P) (q : v992012 g Q) : v992012 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (w283160 σ σ g g P (-Q)).2.2.2.2.2.1 p ((w283160 σ σ g g Q Q).2.2.2.2.1 q)
theorem w528888 (p : v992012 g P) (q : v992012 g' Q) : v992012 (g + g') (P * Q) := (w283160 σ σ g g' P Q).2.2.2.2.2.2.1 p q
theorem w590029 (p : v992012 g P) (k : ℕ) : v992012 (k * g) (P ^ k) := (w283160 σ σ g g P P).2.2.2.2.2.2.2.1 p k
theorem w956974 (p : v992012 g P) (f : σ → τ) : v992012 g (rename f P) := (w283160 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 p f
theorem w048258 (p : v992012 g P) {f : σ → MvPolynomial τ ℤ} (q : ∀ i, v992012 g' (f i)) : v992012 (g + g * g') (aeval f P) :=
  (w283160 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 p f q
theorem w863732 [Fintype τ] {f : τ → MvPolynomial σ ℤ} (q : ∀ i, v992012 g (f i)) :
    v992012 (g + card τ) (∑ i, f i) ∧ v992012 (card τ * g) (∏ i, f i) :=
  (w283160 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f fun i _ => q i
theorem w499880 [Fintype τ] [DecidableEq τ] {M : Matrix τ τ (MvPolynomial σ ℤ)} (q : ∀ i j, v992012 g (M i j)) :
    v992012 (card τ * (g + card τ)) M.det := (w283160 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M q
theorem w196963 {R : MvPolynomial (σ ⊕ τ) ℤ} (q : v992012 g R) (a) : v992012 g ((sumAlgEquiv ℤ σ τ R).coeff a) :=
  (w283160 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R q a
end

end w456828.C.w193593
