import P.M09725
import P.M99866

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module MvPolynomial w439130.v896959 w439130.w906888
open w357961.w560388.w574028 (ex)

def w422681 (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * w640820 F)

def w717789 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + w836812 F

def w784471 {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : w966525 r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (w051846 j G)

def w495716 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ w836812 F ∧ 2 ≤ w640820 F ∧
  w422681 F ≤ 2 * w717789 F ∧ 1 ≤ w717789 F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def w226634 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ w370835 x ∧ w370835 x ≤ w168457 x ∧ w370835 (x * y) = w370835 x + w370835 y ∧
  (∀ k : ℕ, w370835 (x ^ k) = k * w370835 x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * w370835 x

def w299028 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ w202772 q r F H

def w668278 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, w640820 F * Real.exp (w351061.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * w640820 F * Real.exp (w351061.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * w422681 F

def w825341 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ w168457 s₀ ≤ 2 * w422681 F ∧
    r * w168457 β ≤ w168457 y - w370835 y + r * w422681 F ∧ w168457 (y * ζ ^ r) ≤ w370835 y + 2 * r * w422681 F

def w334696 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y = (∏ j, u j ^ ex r j) * y' ∧
    w168457 n₀ ≤ (r ^ 4 + 1) * w422681 F ∧ w168457 y' ≤ w168457 y + (r ^ 4 + 1) * w422681 F ∧
    (∀ j, w168457 (u j) ≤ w370835 y + w422681 F) ∧ w168457 (∏ j, u j ^ (ex r j - 1)) ≤ w370835 y + r ^ 4 * w422681 F ∧
    (1 - 2 / (r : ℝ)) * w370835 y - w439130.F.w538677 (Ideal.span {y}) / finrank ℚ F ≤
      w370835 (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def w062039 : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β = s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    w168457 ζ' ≤ w168457 φ + w422681 F ∧ w168457 ρ' ≤ w168457 β + w168457 s₀ + w422681 F

def w654760 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * w422681 F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ w168457 M ≤ 2 * w422681 F ∧ w168457 t' ≤ w168457 x + w422681 F ∧
    w168457 s' ≤ w168457 y + 3 * w422681 F

def w613604 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ w351061.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (w051846 j G) ≠ 0 ∧ eval ![x, y] (w051846 j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      w351061.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    w168457 x ≤ w351061.ht ((a : F) / b) + w422681 F + Real.log (finrank ℚ F + q + 1) ∧
    w168457 y ≤ w351061.ht ((a : F) / b) + w422681 F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * w422681 F ∧
    w168457 (eval ![x, y] (w051846 j G)) ≤ H + Real.log (q + 1) + q * (w351061.ht ((a : F) / b) + w422681 F) ∧
    w439130.F.w538677 (Ideal.span {eval ![x, y] (w051846 j G)}) / finrank ℚ F ≤ w426654 q G a b + w422681 F ∧
    ∀ i, w168457 ((w051846 j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

structure w842366 {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H h N : ℝ)
    (j : ℕ) (z : w966525 r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (w597723 r K (w051846 j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (w051846 j G) ≠ 0
  w582849 : w784471 j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, w168457 ((w051846 j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : w168457 s₀ ≤ 2 * w422681 F ∧ w168457 n₀ ≤ (r ^ 4 + 1) * w422681 F ∧ w168457 M ≤ 2 * w422681 F
  value : w168457 (w784471 j G z) ≤ H + Real.log (q + 1) + q * (h + w422681 F)
  point : w168457 (z (.inl 0)) ≤ h + w422681 F + Real.log (finrank ℚ F + q + 1) ∧ w168457 (z (.inl 1)) ≤ h + w422681 F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ w370835 (z (.inl 0))
  unit : r * w168457 (z (.inl 2)) ≤ w168457 (w784471 j G z) - w370835 (w784471 j G z) + r * w422681 F ∧
    w168457 (z (.inl 3)) ≤ w370835 (w784471 j G z) + 2 * r * w422681 F
  w464261 : K * w370835 (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * w370835 (w784471 j G z) - N - w422681 F) ≤
    w370835 (z (.inl 7))
  w898368 : w168457 (z (.inl 7)) ≤ K * w168457 (z (.inl 0)) + w370835 (w784471 j G z) + r ^ 4 * w422681 F
  sizes : w168457 (z (.inl 4)) ≤ w168457 (z (.inl 7)) + w422681 F ∧ w168457 (z (.inl 5)) ≤ w168457 (z (.inl 2)) + 3 * w422681 F ∧
    w168457 (z (.inl 6)) ≤ w168457 (w784471 j G z) + (r ^ 4 + 1) * w422681 F ∧
    w168457 (z (.inl 8)) ≤ w168457 (z (.inl 1)) + 3 * w422681 F ∧ w168457 (z (.inl 9)) ≤ w168457 (z (.inl 0)) + w422681 F ∧
    ∀ i, w168457 (z (.inr i)) ≤ w370835 (w784471 j G z) + w422681 F

def w944542 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ w351061.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : w966525 r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    w842366 q r K G H (w351061.ht ((a : F) / b)) (w426654 q G a b) j z s₀ n₀ M

def w564528 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : w966525 r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H → w202772 q r F H ≤ h →
  w842366 q r K G H h N j z s₀ n₀ M →
  w817248 q r K (w051846 j G) h N (w370835 (w784471 j G z)) (w202772 q r F H) z s₀ n₀ M

end w439130.w906888.w042895.v999155
