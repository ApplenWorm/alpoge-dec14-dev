import P.M23309

namespace w439130.E.v798222
open NumberField IsDedekindDomain

def w249131 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → w351061.ht ((a : ℚ) / c) = Real.log c

def w364037 : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (Ideal.absNorm v.asIdeal).Prime ∧
    ∀ n : ℤ, n ≠ 0 → (v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n)

def w433673 : Prop := Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal

def w182287 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    w351061.w647290 ((a : ℚ) / c) ≤ Real.log (w351061.w856042 (a * b * c))

def w763579 : Prop := w364037 → w433673 → w182287

def w393168 : Prop := ∀ (d : ℕ) (ε A A' : ℝ), A ≤ A' → w351061.w588642 d ε A → w351061.w588642 d ε A'

def w520432 : Prop :=
  w249131 → w182287 → ∀ (ε : ℝ) (A : ℕ), 0 ≤ ε → w351061.w588642 1 ε A → w351061.w481361 ε ((3 ^ A : ℕ) : ℝ)

end w439130.E.v798222
