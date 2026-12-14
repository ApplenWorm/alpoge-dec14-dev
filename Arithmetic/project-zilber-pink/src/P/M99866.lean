import P.M92926

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField Module w439130.v896959 w439130.F

def w730886 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (finrank ℚ F : ℝ) * w351061.ht ((x : F) / y) + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) =
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (x : F)) (w (y : F)))

def w340264 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ μ : 𝓞 F, μ ≠ 0 ∧ a₁ * b = μ * a ∧
    (∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤ w351061.ht ((a : F) / b) + w627752 F) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, μ}) : ℝ) ≤ finrank ℚ F * w627752 F

def w841131 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (∀ w : InfinitePlace F, Real.log (max (w (x : F)) (w (y : F))) ≤ w351061.ht ((x : F) / y) + w627752 F) →
  ∀ w : InfinitePlace F, w351061.ht ((x : F) / y) - finrank ℚ F * w627752 F ≤ Real.log (max (w (x : F)) (w (y : F)))

def w834516 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)),
  G ≠ 0 → G.IsHomogeneous q → ∀ (x y : 𝓞 F) (H : ℝ), (∀ w : InfinitePlace F, H ≤ Real.log (max (w (x : F)) (w (y : F)))) →
    ∃ j : ℕ, j ≤ finrank ℚ F + q ∧ w009707 G (-(j : 𝓞 F)) 1 ≠ 0 ∧
      ∀ w : InfinitePlace F, H - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w ((x : F) + j * y))

def w574053 : Prop := ∀ (R : Type) [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R),
  (∀ q, G.IsHomogeneous q → (w381272 j G).IsHomogeneous q) ∧
  (∀ x y : R, w009707 (w381272 j G) (x + j * y) y = w009707 G x y) ∧
  w009707 (w381272 j G) 0 1 = w009707 G (-j) 1 ∧
  (∀ (S : Type) [CommRing S] (f : R →+* S), map f (w381272 j G) = w381272 (f j) (map f G)) ∧
  w381272 (-j) (w381272 j G) = G

def w151706 : Prop := ∀ (K : Type) [Field K] (j : K) (G : MvPolynomial (Fin 2) K),
  Squarefree G → Squarefree (w381272 j G)

def w907107 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (j : ℕ), G.IsHomogeneous q → 0 ≤ B → (∀ i, w168457 (G.coeff i) ≤ B) →
    ∀ i, w168457 ((w381272 (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (j + 1)) + Real.log (q + 1)

def w608369 : Prop := ∀ (R : Type) [CommRing R] (q : ℕ) (G : MvPolynomial (Fin 2) R), G.IsHomogeneous q →
  (∀ i, (w193011 G).coeff i =
    if i ≤ q then G.coeff (Finsupp.single 0 (q - i) + Finsupp.single 1 i) else 0) ∧
  ∀ (S : Type) [CommRing S] (f : R →+* S), w193011 (map f G) = (w193011 G).map f

def w760882 : Prop := ∀ (K : Type) [Field K] [CharZero K] (q : ℕ) (G : MvPolynomial (Fin 2) K),
  G.IsHomogeneous q → Squarefree G → w009707 G 0 1 ≠ 0 →
    (w193011 G).natDegree = q ∧ (w193011 G).Separable

def w177925 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (f : Polynomial (𝓞 F)) (B' : ℝ),
  1 ≤ q → f.natDegree = q → (f.map (algebraMap (𝓞 F) F)).Separable → 0 ≤ B' → (∀ i, w168457 (f.coeff i) ≤ B') →
    ∃ (w965044 : 𝓞 F) (u w : Polynomial (𝓞 F)), w965044 ≠ 0 ∧ u * f + w * Polynomial.derivative f = Polynomial.C w965044 ∧
      w168457 w965044 ≤ 8 * q ^ 2 * (B' + 1)

def w964054 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * w627752 F ∧
    w168457 (y * ζ ^ r) ≤ w370835 y / finrank ℚ F + r * w627752 F ∧
    w168457 α ≤ (w168457 y - w370835 y / finrank ℚ F) / r + finrank ℚ F * w627752 F

def w107227 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (x y : 𝓞 F), y ≠ 0 → w009707 G x y ≠ 0 →
    w538677 (Ideal.span {w009707 G x y}) ≤
      finrank ℚ F * w708932 q G x y + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ)

def w676265 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (a b a₁ μ : 𝓞 F), G.IsHomogeneous q → b ≠ 0 → μ ≠ 0 → a₁ * b = μ * a →
    w708932 q G a₁ μ = w708932 q G a b

def w056333 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (j : ℕ) (x y : 𝓞 F), w708932 q (w381272 (j : 𝓞 F) G) (x + j * y) y = w708932 q G x y

def w096725 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (x y : 𝓞 F), G.IsHomogeneous q → 0 ≤ B → (∀ i, w168457 (G.coeff i) ≤ B) →
    w168457 (w009707 G x y) ≤ B + Real.log (q + 1) + q * max (w168457 x) (w168457 y)

def w190835 : Prop := w912693 → w730886
def w165497 : Prop := w093795 → w730886 → w340264
def w134635 : Prop := w730886 → w841131
def w754252 : Prop := w574053 → w151706
def w240435 : Prop := w093795 → w287648 → w964054
def w411719 : Prop := w574053 → w056333

end w439130.w000119
