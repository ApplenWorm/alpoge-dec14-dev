import P.M39600

noncomputable section
namespace w403962.w897473
open Polynomial w357961.w560388.w846893

def w223656 : Fin 3 → Fin 5 := ![0, 1, 2]

def w076321 (l : Fin 5) (j : Fin 2) : v973332 w501759 := ⟨(l, (j : ℕ)), j.isLt⟩

def w236479 (K : Type) [CommRing K] : w292256 K →ₐ[K] v129527 K w501759 :=
  MvPolynomial.rename fun v => w076321 (w223656 v.1) v.2

def w489540 {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K :=
  fun v => (ζ (w223656 v.1)).coeff v.2

def w072503 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (v129527 K w501759) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w317477 p w501759 K)
    (w611698 G m0 q)

def w922048 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) : w292256 K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w579048 p K)
    (w324745 G)).coeff i

end w403962.w897473
