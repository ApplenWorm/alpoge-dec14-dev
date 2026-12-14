module
public import P.M52362

@[expose] public section

noncomputable section
namespace w439130.w843312.w798481
open NumberField Module Polynomial IntermediateField w351061 w387988.w897473

def w441203 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K), w887255 G t y → w027929 G n →
    (v566686 k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (v566686 k K).encard + c) ∧ w236986 k K ≤ c

def w016441 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  2 ≤ w236986 k K → ∃ (G : k[X][X]) (t y : K), w887255 G t y ∧ w027929 G (n (w236986 k K))

def w885911 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ n, ∃ (N : ℕ) (C₁ : ℝ), ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K] (G : F₀[X][X])
    (t y : K), finrank ℚ F₀ = d → w030724 F K → 2 ≤ w236986 F K → w887255 (G.map (mapRingHom (algebraMap F₀ F))) t y →
    w027929 G n → (Prod.fst '' {p : F₀ × F₀ | G.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + v319926 G + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) < ht p.1 + ht p.2}).encard ≤ N

def w944021 (n : ℕ → ℕ) (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ g, 2 ≤ g → ∃ C₁ : ℝ, ∀ η > (0 : ℝ), ∃ N : ℕ,
  ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K]
    (G : F₀[X][X]) (t y : K) (T : Set (F₀ × F₀)) (H : ℝ), finrank ℚ F₀ = d → w030724 F K → w236986 F K = g →
    w887255 (G.map (mapRingHom (algebraMap F₀ F))) t y → w027929 G (n g) → v319926 G ≤ H →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ H) → N < (Prod.fst '' T).encard →
      (∃ (G' : F₀[X][X]) (t' y' : K), w887255 (G'.map (mapRingHom (algebraMap F₀ F))) t' y' ∧ w027929 G' (n g) ∧
        v319926 G' ≤ η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C) ∧
      ∃ p ∈ T, ht p.1 + ht p.2 ≤ C₁ * v319926 G + η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C

def w643253 : Prop :=
  (∀ d, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ), finrank ℚ F ≤ d → adjoin ℚ T = ⊤ →
    0 ≤ H → (∀ x ∈ T, ht x ≤ H) → Real.log |(discr F : ℝ)| ≤ c * (1 + H)) ∧
  (∀ (d : ℕ) (H : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B) ∧
  ∀ (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀), ht (f x) = ht x

def w759105 : Prop := ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → w439130.V.w389554 𝒟 err → w885911 𝒟 err

def w405211 (n : ℕ → ℕ) : Prop :=
  ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → w439130.V.w389554 𝒟 err → w944021 n 𝒟 err

def w174792 : Prop := w441203 → w643253 → ∀ n, w016441 n →
  (∀ d, w885911 {d} fun C L => C * (1 + L)) → (∀ d, w944021 n {d} fun C L => C * (1 + L)) → v998863

def w916351 : Prop := w441203 → ∀ n, w016441 n →
  (w885911 Set.univ fun C L => C * (1 + L)) → (w944021 n Set.univ fun C L => C * (1 + L)) → w306612

def w826663 : Prop := w643253 → w306612 → w919933

def w823247 : Prop := w441203 → w643253 → ∀ n, w016441 n →
  (∀ d, w885911 {d} fun C L => L + C) → (∀ d, w944021 n {d} fun C L => L + C) → w301606

def w006580 : Prop := w441203 → w301606 → w944194

end w439130.w843312.w798481
