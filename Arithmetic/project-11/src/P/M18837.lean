import P.M77875

section

noncomputable section
namespace w403962.w759676
open MvPolynomial IntermediateField
structure w647568 (X b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) where
  Θ : w658516 s
  hΘ : v489348 X b Θ ∧ (minpoly (w222586 s) Θ).natDegree ≤ b
  χ : w658516 s →+* ℂ
  hχ : ∀ i, χ (v671116 (MvPolynomial.X i)) = t i
  g₀ : ℤ
  hg : g₀ ≠ 0 ∧ g₀.natAbs ≤ X ^ b
  y : Fin d → w658516 s
  hy : ∀ i, (y i : w384117 s) ∈ (w932981 s)⟮(Θ : w384117 s)⟯ ∧ v489348 X b (y i) ∧ χ (y i) = g₀ * c i
  ζ : w658516 s
  hζ : (ζ : w384117 s) ∈ (w932981 s)⟮(Θ : w384117 s)⟯ ∧ ζ ^ d.factorial = 1 ∧
    IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : w384117 s) / g₀) P = ((v671116 (MvPolynomial.X j) : w658516 s) : w384117 s)

def w797187 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : v750023 X b s r (w913974 d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (w647568 X (G b) s d S.v812463 fun i => σ i x₀)

structure v540362 (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : w658516 s)
    (f : Φ → (w932981 s)⟮(Θ : w384117 s)⟯) where
  dl : w222586 s
  δ : w222586 s
  el : Φ → Polynomial (w222586 s)
  small : v721114 X b dl ∧ v721114 X b δ ∧ w901085 X b (minpoly (w222586 s) Θ) ∧
    ∀ φ, w901085 X b (el φ) ∧ w901085 X b (minpoly (w222586 s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((v671116 dl : w658516 s) : w384117 s) * (f φ : w384117 s) =
    (Polynomial.aeval Θ (el φ) : w658516 s)
  A : Type
  [ring : CommRing A]
  ι : A →+* (w932981 s)⟮(Θ : w384117 s)⟯
  inj : Function.Injective ι
  T : Fin s → A
  x : Φ → A
  lift : (∀ i, ι (T i) = w577011 _ i) ∧ ∀ φ, ι (x φ) = f φ
  spec : ∀ (S : Type) [CommRing S] (T' : Fin s → S) (w223361 : S) (v : Φ → S), IsUnit (aeval T' dl) →
    (minpoly (w222586 s) Θ).eval₂ (aeval T').toRingHom w223361 = 0 →
    (∀ φ, aeval T' dl * v φ = (el φ).eval₂ (aeval T').toRingHom w223361) →
    IsUnit ((minpoly (w222586 s) Θ).derivative.eval₂ (aeval T').toRingHom w223361) ∧
    (∀ φ, (minpoly (w222586 s) (Polynomial.aeval Θ (el φ))).eval₂ (aeval T').toRingHom
      ((el φ).eval₂ (aeval T').toRingHom w223361) = 0) ∧
    ∃ ρ : A →+* S, (∀ i, ρ (T i) = T' i) ∧ ∀ φ, ρ (x φ) = v φ
  sep : ∀ χ : w658516 s →+* ℂ, χ (v671116 δ) ≠ 0 → ∀ φ,
    ((minpoly (w222586 s) (Polynomial.aeval Θ (el φ))).map (χ.comp v671116)).Separable ∧
    ∀ c, ((minpoly (w222586 s) (Polynomial.aeval Θ (el φ))).map (χ.comp v671116)).IsRoot c →
      ∃ ϑ, ((minpoly (w222586 s) Θ).map (χ.comp v671116)).IsRoot ϑ ∧ c = (el φ).eval₂ (χ.comp v671116) ϑ

def w109198 {s : ℕ} {K : w246491 s} {w421579 : Type} (v : w421579 → K) (β : Fin s → Option w421579)
    (i : Fin s) : K :=
  (β i).elim (w577011 K i) v

def w896750 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ))
      (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C
    (σ i x))

def w259408 : Prop := w896750 → w949550 w757616

def w596990 : Prop :=
  w689631 → w287648 → w997316 → w075802 → w482196 → w567295 → w740872 →
      w999631 →
    w949550 w393822

end w403962.w759676
