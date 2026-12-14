import P.M95527

noncomputable section
namespace w439130.F
open NumberField Module w439130.v896959
open w357961.w560388.w574028 (ex)

def w370835 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def w538677 {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def v034202 {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2
def w249760 (z : ℂ) : ℂ := 4 * z / (1 + z) ^ 2

def w859182 (d : ℕ) : ℕ := 100 * (d + 1) ^ 3
def w288696 (d r : ℕ) : ℕ := 100 * (w859182 d + (d + 1) * r ^ 4)

def w650560 : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ w627752 F

def w287648 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  w168457 (x * y) ≤ w168457 x + w168457 y ∧ w168457 (x + y) ≤ max (w168457 x) (w168457 y) + 1 ∧ w168457 (-x) = w168457 x ∧ 0 ≤ w168457 x ∧
  (y ≠ 0 → w168457 x ≤ w168457 (x * y) + ((finrank ℚ F : ℝ) - 1) * w168457 y) ∧
  (x ≠ 0 → 0 ≤ w370835 x ∧ w370835 x ≤ finrank ℚ F * w168457 x) ∧ (x ≠ 0 → y ≠ 0 → w370835 (x * y) = w370835 x + w370835 y) ∧
  ∀ n : ℤ, w168457 (n : 𝓞 F) = v023688 n ∧ w370835 (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|

def w093795 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (w627752 F) * t w

def w912693 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * w351061.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    w370835 c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))

def w253752 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F) (B : ℝ), 0 ≤ B →
  (∀ w : InfinitePlace F, w X ≤ Real.exp B) → ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧
    w168457 c ≤ w351061.ht X + w627752 F ∧ w168457 a ≤ w351061.ht X + w627752 F + B ∧ w168457 (c - a) ≤ w351061.ht X + w627752 F + B + 1 ∧
    finrank ℚ F * (w351061.ht X - B) ≤ w370835 c ∧ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * w627752 F

def w043987 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), a ≠ 0 → c ≠ 0 → c - a ≠ 0 →
  w538677 (Ideal.span {a}) + w538677 (Ideal.span {c - a}) + w538677 (Ideal.span {c}) ≤
    finrank ℚ F * w351061.w647290 ((a : F) / c) + 3 * Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ)

def w475321 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - w538677 I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)

def v265048 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y₂ : 𝓞 F), n ≠ 0 ∧
    Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * w627752 F ∧ (n : 𝓞 F) * y = (∏ j, u j ^ ex r j) * y₂ ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → w168457 (∏ j, u j ^ k j) ≤ w168457 y + (r : ℝ) ^ 4 * w627752 F) ∧
    (1 - 2 / (r : ℝ)) * w370835 y - w538677 (Ideal.span {y}) ≤ w370835 (∏ j, u j ^ (ex r j - 1))

def w396625 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * w627752 F ∧
    w168457 (y * ζ ^ r) ≤ w370835 y / finrank ℚ F + r * w627752 F ∧ w168457 α ≤ w168457 y / r + finrank ℚ F * w627752 F

def v727225 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
    Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) + w859182 (finrank ℚ F) * w627752 F ∧
    w168457 s ≤ finrank ℚ F * w168457 c + w859182 (finrank ℚ F) * w627752 F

def w339979 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  w351061.ht (y + 1) ≤ w351061.ht y + Real.log 2 ∧ w351061.ht (2 * y) ≤ w351061.ht y + Real.log 2 ∧
  w351061.ht y⁻¹ = w351061.ht y ∧ w351061.ht (y ^ 2) = 2 * w351061.ht y ∧ w351061.ht (-y) = w351061.ht y

def w645534 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ -1 →
  2 * w351061.ht X - 5 ≤ w351061.ht (v034202 X) ∧ w351061.ht (v034202 X) ≤ 2 * w351061.ht X + 5

def w678830 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ 0 → X ≠ 1 → X ≠ -1 →
  w351061.w647290 (v034202 X) ≤ w351061.w647290 X + w351061.ht X + 2

def w332918 : Prop := ∀ (d : ℕ) (z : ℂ) (i j : ℕ), i < j → j ≤ i + d → (2 : ℝ) * 16 ^ d < ‖w249760^[i] z‖ →
  ‖w249760^[j] z‖ ≤ (2 : ℝ) * 16 ^ d

def v992012 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
  w351061.w647290 x ≤ (1 - δ) * w351061.ht x → 5 ≤ w351061.ht x →
  ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
    w351061.ht x ≤ w351061.ht X ∧
    δ / 2 ^ (finrank ℚ F + 2) * w351061.ht X - (7 * finrank ℚ F + 5) ≤ w351061.ht X - w351061.w647290 X

def w673210 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F),
  X ≠ 0 → X ≠ 1 → (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) →
  δ * w351061.ht X - (7 * finrank ℚ F + 5) ≤ w351061.ht X - w351061.w647290 X →
  (w288696 (finrank ℚ F) r : ℝ) * w627752 F ≤ w351061.ht X →
  ∃ z : v574918 r → 𝓞 F, w406886 (finrank ℚ F) r δ (w351061.ht X) (w288696 (finrank ℚ F) r * w627752 F) z

def w674207 : Prop := w339979 → w645534
def w959243 : Prop := w645534 → w678830 → w332918 → v992012
def w496733 : Prop := w093795 → w912693 → w287648 → w253752
def w881934 : Prop := w475321 → w093795 → w287648 → v265048
def w511393 : Prop := w093795 → w287648 → w396625

end w439130.F
