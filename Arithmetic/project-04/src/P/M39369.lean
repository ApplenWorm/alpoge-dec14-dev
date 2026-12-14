import P.M73592
import P.M29184

noncomputable section

namespace w439130.w494928

open MvPolynomial NumberField Module Height IsDedekindDomain Filter V.w618655 v518328 w772194

variable {M r s : ℕ}

def w927390 (X : w379801 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) : ENNReal :=
  limsup (fun m : ℕ => X.n.factorial * (Module.rank ℚ (Submodule.span ℚ {f | X.w884518 B m 0 f})).toENat /
    (m : ENNReal) ^ X.n) atTop

def v665907 {N : ℕ} (S : Set (v506607 N)) (c : ℝ) : Prop := ∀ f : ℂ → v506607 N, DifferentiableOn ℂ f (Metric.ball 0 1) →
  (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ∈ S) → w189011 (f 0) (deriv f 0) ≤ c

def v080867 {R : Type} [CommRing R] (θ : R) (y : Fin (M + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : R :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim θ y) P

def w232148 (g e : ℕ) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : Prop :=
  P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e ∧ v992012 g P

def v439092 {R : Type} [CommRing R] (θ : R) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) : Set (Fin (M + 1) → R) :=
  {y | y ≠ 0 ∧ (∀ i, v080867 θ y (E i) = 0) ∧ ∃ j, v080867 θ y (B j) ≠ 0}

def v064836 {F : Type} [Field F] [NumberField F] (θ : F) (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (e : Fin r → ℕ) (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ j, ∃ b, v.valuation F (v080867 θ y (B j)) < v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)

variable (G : ℕ → ℕ)

def w707096 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ), v999155 g B e ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : w379801 M, 0 < X.n → w440010 X.x y → (∀ ρ, v992012 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      1 ≤ g * w927390 X B) →
    logHeight y ≤ G (g + finrank ℚ F) * (1 + v655071 B e y + Real.log |(discr F : ℝ)|)

def w640991 : Prop := ∀ (g M r s : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
  (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ), M + r ≤ g → (∀ i, w232148 g (a i) (E i)) →
  (∀ j, w232148 g (e j) (B j)) → ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F),
    w536890 g ![(θ : F)] → v665907 (v439092 (σ θ) E B) g → ∀ y ∈ v439092 (θ : F) E B,
      logHeight y ≤ G (g + finrank ℚ F) * (1 + v064836 (θ : F) B e y + Real.log |(discr F : ℝ)|)

def w451509 : Prop := Computable (w126701^[2] const) ∧ w707096 (w126701^[2] const) ∧ w640991 (w126701^[2] const)

end w439130.w494928
