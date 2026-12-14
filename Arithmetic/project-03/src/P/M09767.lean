module
public import P.M90199

@[expose] public section

noncomputable section
namespace w439130.w364882.w740349
open MvPolynomial w439130.V.w618655

def w021680 {K σ : Type} [CommRing K] (ζ : K) (t : σ → K) (x : K)
    (H : Polynomial (MvPolynomial (Option σ) ℤ)) : K :=
  H.eval₂ (aeval fun o : Option σ => o.elim ζ t).toRingHom x

abbrev spec {σ : Type} (k : Type) [CommRing k] (ω : k) : MvPolynomial (Option σ) ℤ →+* MvPolynomial σ k :=
  (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ k)).toRingHom

def w738993 {K k : Type} [CommRing K] [CommRing k] (ζ : K) (ω : k) : Prop :=
  ∀ r : Polynomial ℤ, Polynomial.aeval ζ r = 0 → Polynomial.aeval ω r = 0

def w857070 {K σ : Type} [CommRing K] (ζ : K) (t : σ → K) (x : K)
    (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Prop :=
  W.Monic ∧ 0 < W.natDegree ∧ w021680 ζ t x W = 0 ∧
    ∀ R : Polynomial (MvPolynomial (Option σ) ℤ), R.natDegree < W.natDegree → w021680 ζ t x R = 0 →
      ∀ (k : Type) [Field k] (ω : k), w738993 ζ ω → R.map (spec k ω) = 0

section Loc
variable {k σ : Type} [Field k]

abbrev w518877 (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k) : Type :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))

abbrev v215978 (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k) :
    Polynomial (MvPolynomial σ k) →+* w518877 W den :=
  (algebraMap (Polynomial (MvPolynomial σ k) ⧸ Ideal.span {W}) (w518877 W den)).comp (Ideal.Quotient.mk _)

def w267278 {ι : Type} (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k)
    (num : ι → Polynomial (MvPolynomial σ k)) : MvPolynomial ι k →+* w518877 W den :=
  eval₂Hom ((v215978 W den).comp (Polynomial.C.comp C)) fun l =>
    v215978 W den (num l) * IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))

structure v006515 {ι : Type} (J : Ideal (MvPolynomial ι k)) (base : σ → MvPolynomial ι k) (P : MvPolynomial ι k)
    (den : MvPolynomial σ k) (num : ι → Polynomial (MvPolynomial σ k)) (W : Polynomial (MvPolynomial σ k)) :
    Prop where
  w175268 : W.eval₂ (aeval base).toRingHom P ∈ J
  w202278 : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom P ∈ J
  w300106 : ∀ F ∈ J, w267278 W den num F = 0
  w459108 : ∀ j, w267278 W den num (base j) = v215978 W den (Polynomial.C (X j))
  w879305 : w267278 W den num P = v215978 W den Polynomial.X

end Loc
end w439130.w364882.w740349
