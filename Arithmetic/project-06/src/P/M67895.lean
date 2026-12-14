import P.M43222

noncomputable section
namespace w439130.w906888
open NumberField Module MvPolynomial

section Defs
variable {F : Type} [Field F] [NumberField F]
def w285693 {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop := ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
def w459751 {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, w285693 b g ∧ house (x - g) ≤ ε
def w824881 (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop := (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i = j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
def w748197 (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ w285693 (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D
def w576920 {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
def w923389 {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop := ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
def w521189 {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
def w465618 {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
structure v381033 {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  w215121 : w899539 s Λ
  w671160 : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ w740804 F + Real.log (w423536 F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧ w824881 (fun i => v080867 s (c i)) G ∧
    ∀ i, w548576 ℓ (c i) (2 * G)
end Defs

def w468283 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 8 * v436608 F * finrank ℚ F * w640820 F ≤ g →
  ∃ (s : Fin (v436608 F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (v436608 F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    w824881 (fun i => v080867 s (c i)) ((2 * g) ^ v436608 F * g) ∧
    ∀ i, w548576 (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ v436608 F * g))
def w627682 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G D ε : ℝ), 1 ≤ G →
  w824881 b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * w740804 F + 5 ≤ D → 0 < ε → ε ≤ Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, w285693 b g → w459751 b ((s : F) * g) ε → w748197 g (Real.exp (7 * D)) ε D
def w452771 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ), 2 * w740804 F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    w748197 (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S, w459751 (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
def w714958 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 → house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * v436608 F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ w640820 F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - v080867 t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ v436608 F * (Real.exp A + 2)
def w319393 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → w824881 b G → a ≠ 0 → house (a : F) ≤ Real.exp A → w740804 F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (v436608 F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (v436608 F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i, v080867 t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * v436608 F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * v436608 F * A) * (1 + house ((a * x : 𝓞 F) : F))
def w312954 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧ ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
def w623336 : Prop := w468283 → w627682 → w452771 → w714958 → w319393 →
  w312954 → w482603

def v064536 {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) : Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
def w567924 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F) (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, w465618 ℓ k P B → w521189 ℓ m (w576920 s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', w465618 (r := r) ℓ k P B → w465618 ℓ k' P' B' → w465618 ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, w548576 ℓ c B → ∃ P, w465618 ℓ 1 P B ∧ aeval s P = v080867 s c
def w093355 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), w899539 s Λ → (∀ i, s' (e i) = s i + v i) → 1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) → w899539 s' (10 * Λ + 5)
def w074755 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ), v381033 s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, v080867 s c = x ∧ w548576 ℓ c (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
def w039018 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
  v381033 s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) = v064536 s ∧
    ∀ j, w465618 ℓ 2 (κ j) (Real.exp (8 * Λ))
def w409497 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) (δ : 𝓞 F),
  v381033 s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, w923389 2 (w576920 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧ w465618 ℓ 4 P (Real.exp (40 * Λ))
def w520344 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F),
  Function.Surjective (v080867 s) → (∀ i, ∃ P, w923389 2 (w576920 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, w923389 m (w576920 s P) (C (δ ^ m ^ 3) * η)
def w196673 : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ), M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M
def w445581 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (v080867 s) → M.IsMaximal → v064536 s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ v064536 s) ∧ ∃ t ∉ M, ∀ P ∈ v064536 s, t * P ∈ Ideal.span (Set.range f)
def w897295 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (v080867 s) → (∀ i, ∃ P, w923389 2 (w576920 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, w923389 a (w576920 s P) 0 → P ∈ v064536 s ^ a
def w268068 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), v381033 s ℓ Λ →
  1 ≤ B → ∀ P, w923389 a (w576920 s P) 0 → w521189 ℓ (a + 1) (w576920 s P) B →
    ∃ P', w923389 (a + 1) (w576920 s P') (w576920 s P) ∧ w465618 ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
def w538062 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), v381033 s ℓ Λ →
  0 ≤ B → ∀ η, w521189 ℓ m η B → ∃ P, w521189 ℓ m (η - w576920 s P) (Real.exp (10 * m * Λ)) ∧
    w465618 ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + v436608 F)) * B + Real.exp (3 * m * Λ))
def w101420 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), v381033 s ℓ Λ →
  0 ≤ B → ∀ P, w521189 ℓ m (w576920 s P) B → ∃ P', w923389 m (w576920 s P') (w576920 s P) ∧
    w465618 ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + v436608 F)) * B + Real.exp (200 * m ^ 3 * Λ))
def w505814 : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 → ∃ θ : 𝓞 F,
  house (θ : F) ≤ w640820 F * house (δ : F) ^ 2 ∧ ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (v080867 s) → (∀ i, ∃ P, w923389 2 (w576920 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), w923389 2 (w576920 s P) (X i - C a * X i₁)

end w439130.w906888
