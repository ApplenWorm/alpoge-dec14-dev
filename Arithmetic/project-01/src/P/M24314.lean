module
public import P.M88644

@[expose] public section

namespace w439130.w364882.w030316
open MvPolynomial w439130.V.w618655

variable {σ τ : Type}

theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 hg hP

theorem w231464 (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.1

theorem w248387 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem w954167 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (i : σ) :
    v992012 (2 * g) (pderiv i P) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem w903527 {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : v992012 g P) :
    v992012 g (rename f P) :=
  (w951798 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

end w439130.w364882.w030316
