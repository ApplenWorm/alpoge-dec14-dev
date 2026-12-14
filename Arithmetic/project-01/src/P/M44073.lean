module
public import P.M71087
public import P.M24050

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

def w537826 (x k : ℤ) : ℕ := ∏ p ∈ k.natAbs.primeFactors, if (p : ℤ) ∣ x then p ^ 2 else p

def w588313 (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
    W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|

def w445573 (W : WeierstrassCurve ℤ) : ℕ := w537826 W.c₄ W.Δ

def w102580 (x y : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ x ∧ (p : ℤ) ^ 6 ∣ y)

def w053816 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    |(x : ℝ)| ≤ C * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (2 + δ)

def w333261 : Prop := w705132 → w053816

def w672218 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → w102580 x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ≤
      C * (w537826 x (x ^ 3 - y ^ 2) : ℝ) ^ (6 + δ)

def w850666 : Prop := w705132 → w672218

def w107107 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    (|W.Δ| : ℝ) ≤ C * (w445573 W : ℝ) ^ (6 + δ)

def w402072 : Prop := w705132 → w107107

def w713410 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤ C * (w445573 W : ℝ) ^ (6 + δ)

def w653154 : Prop := w705132 → w713410

def w486342 : Prop :=
  ∀ X : ℕ, {q : ℤ × ℤ | ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ w588313 W ∧
    w445573 W ≤ X ∧ q = (W.c₄, W.c₆)}.Finite

section NumberField

variable {F : Type} [Field F] [NumberField F]

def w601363 (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : Prop :=
  v.valuation F x ≤ WithZero.exp (-(n : ℤ))

noncomputable def w698702 (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)

def w737083 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  w601363 v W.a₁ 0 ∧ w601363 v W.a₂ 0 ∧ w601363 v W.a₃ 0 ∧ w601363 v W.a₄ 0 ∧ w601363 v W.a₆ 0

def w116968 (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F) : Prop :=
  (∃ C : WeierstrassCurve.VariableChange F, W' = C • W) ∧ w737083 v W'

noncomputable def w029572 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ W', w116968 v W W' ∧ ¬ w601363 v W'.Δ (n + 1)}

open scoped Classical in
noncomputable def v405730 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if w029572 v W = 0 then 0
  else if ∃ W', w116968 v W W' ∧ ¬ w601363 v W'.Δ (w029572 v W + 1) ∧ ¬ w601363 v W'.c₄ 1 then 1
  else 2

noncomputable def w072606 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w029572 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def w372971 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (v405730 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def w420111 (W : WeierstrassCurve F) : F := W.c₄ ^ 3 / W.Δ

end NumberField

def w784775 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      w072606 W ≤ (6 + δ) * w372971 W + A * (1 + log |(discr F : ℝ)|)

def w087820 : Prop := v419420 → w784775

def w854634 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      w072606 W ≤ (6 + δ) * (w372971 W + log |(discr F : ℝ)| / d) + C

def w099514 : Prop := w162257 → w854634

def w539451 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (w420111 W) ≤ (6 + δ) * w372971 W + A * (1 + log |(discr F : ℝ)|)

def w269799 : Prop := v419420 → w539451

def w813913 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (w420111 W) ≤ (6 + δ) * (w372971 W + log |(discr F : ℝ)| / d) + C

def w318876 : Prop := w162257 → w813913

def w591863 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))),
    {j : F | ∃ W : WeierstrassCurve F, W.Δ ≠ 0 ∧ j = w420111 W ∧ ∀ v ∉ S, w029572 v W = 0}.Finite

def w516546 : Prop := w539451 → w591863

def w195706 (ε K : ℝ) : Prop :=
  ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c →
    ((max (max |a| |b|) |c| : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
      (w856042 ((a / (Int.gcd a b : ℤ)) * (b / (Int.gcd a b : ℤ)) * (c / (Int.gcd a b : ℤ))).natAbs : ℝ) ^ (1 + ε)

def w129370 : Prop := ∀ ε K : ℝ, w481361 ε K → w195706 ε K

def w831085 (ε K : ℝ) : Prop :=
  ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) ≤
      K * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (1 + ε)

def w884168 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → w195706 ε K → w831085 ε K

def w487119 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, w831085 ε K) → w053816

def w168928 (ε K : ℝ) : Prop :=
  ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → w102580 x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) ≤
      K * (w537826 x (x ^ 3 - y ^ 2) : ℝ) ^ (1 + ε)

def w261845 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → w195706 ε K → w168928 ε K

def w635033 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, w168928 ε K) → w672218

def w880273 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W → ∀ u : ℕ, 0 < u →
    (u : ℤ) ^ 4 ∣ W.c₄ → (u : ℤ) ^ 6 ∣ W.c₆ → u ≤ 6

def w716492 (ε K : ℝ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      6 ^ 12 * (K * (36 * (w445573 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))

def w147991 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → w880273 → w168928 ε K → w716492 ε K

def w615142 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, w716492 ε K) → w713410

def w345409 : Prop := w713410 → w107107

def w250011 : Prop := w713410 → w486342

section w585578

variable {F : Type} [Field F] [NumberField F]

noncomputable def w914237 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  (w698702 v W.Δ - w029572 v W) / 12

noncomputable def w033364 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  w698702 v W.c₄ - 4 * w914237 v W

noncomputable def w932616 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  w698702 v W.c₆ - 6 * w914237 v W

noncomputable def w291182 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  min (3 * w033364 v W) (min (2 * w932616 v W) (w029572 v W + w698702 v (1728 : F)))

end w585578

def w524914 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F),
    W.Δ ≠ 0 → w116968 v W W' → ¬ w601363 v W'.Δ (w029572 v W + 1) → ∀ t : ℕ,
      w601363 v W'.c₄ (4 * t) → w601363 v W'.c₆ (6 * t) → w601363 v (6 : F) t

open scoped Classical in
def w917284 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
      w291182 v W + (if v.valuation F (w420111 W / 1728) ≠ 1 ∨
          v.valuation F (w420111 W / 1728 - 1) ≠ 1 then 1 else 0) ≤
        w033364 v W + w932616 v W + v405730 v W + 4 * w698702 v (6 : F)

def w275090 : Prop := w524914 → w917284

def w309048 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    w072606 W ≤ ht (w420111 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ∧
    3 * ((∑ᶠ v : HeightOneSpectrum (𝓞 F), (w033364 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F) ≤ ht (w420111 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ∧
    2 * ((∑ᶠ v : HeightOneSpectrum (𝓞 F), (w932616 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F) ≤ ht (w420111 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F + log 2

def w716368 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → (W.c₄ = 0 ∨ W.c₆ = 0) →
    w072606 W ≤ 5 * w372971 W + 12 * log 6

def w674443 (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
    (1 - 5 * ε) / 6 * max (w072606 W) (ht (w420111 W) - log 1728) ≤
      (1 + ε) * (w372971 W + 8) + A * (1 + log |(discr F : ℝ)|)

def w340536 : Prop :=
  ∀ (d : ℕ) (ε A : ℝ), 0 < ε → ε < 1 / 5 → w588642 d ε A → w917284 → w309048 → w716368 →
    w674443 d ε A

def w044962 (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
    (1 - 5 * ε) / 6 * max (w072606 W) (ht (w420111 W) - log 1728) ≤
      (1 + ε) * (w372971 W + 8 + log |(discr F : ℝ)| / d) + C

def w782516 : Prop :=
  ∀ (d : ℕ) (ε C : ℝ), 0 < ε → ε < 1 / 5 → w725609 d ε C → w917284 → w309048 →
    w716368 → w044962 d ε C

def w686319 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∀ d : ℕ, ∃ A : ℝ, w674443 d ε A) → w784775 ∧ w539451

def w073408 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∀ d : ℕ, ∃ C : ℝ, w044962 d ε C) →
    w854634 ∧ w813913

end w387988
