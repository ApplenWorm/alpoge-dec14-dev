import P.M91836

noncomputable section
namespace w439130.w906888.w731238.w853034
open w357961.w560388.w846893 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

variable (p) in
def w474281 {S : Type} [CommRing S] (i : ℕ) (ξ : WittVector p S) : WittVector p S :=
  (⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ

variable (dep : ι → ℕ) (c : ℕ → ℕ) (K : Type) [CommRing K] in
def v908241 (y : w300491 p ι K) : v129527 K dep :=
  ∏ β : v973332 dep, w360443 c (dep β.1.1)
    (WittVector.map (C : K →+* v129527 K dep) (w474281 p (dep β.1.1 - 1 - β.1.2) (y β.1.1))) (X β)

variable {dep : ι → ℕ} (c : ℕ → ℕ) {K A : Type} [CommRing K] [CommRing A] [Algebra K A] in
def w068427 (D : ℕ) (n : v973332 dep → ℕ → A) (β : v973332 dep) (ξ : WittVector p K) : A :=
  ∏ i ∈ Finset.range D, w360443 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (-w474281 p i ξ)) (n β i)

end w439130.w906888.w731238.w853034
