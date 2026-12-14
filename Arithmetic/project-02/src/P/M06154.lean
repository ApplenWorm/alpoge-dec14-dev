import P.M14599
import P.M03171
import P.M43151

noncomputable section
namespace w439130.w285463
open w705092 Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

section
variable {F : Type} [Field F] [NumberField F]

def Pair.w392824 (P : Pair F) (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, P.w127933 (l.valuation F).valuationSubring

def bound (S : Finset (HeightOneSpectrum (𝓞 F))) (a b B : ℝ) : ℝ :=
  a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B

end

def w212658 (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (x : C.v294081)
  j S, finrank ℚ F ≤ r → C.w236986 = g → w877088 x j → C.w392824 S →
    w493557 g (w801563 j) (bound S (1 + ε) (1 + ε) B)

def w199020 (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) j I S,
  finrank ℚ F ≤ r → P.C.w236986 = g → P.v838020 = n → w877088 P.x j → P.v450328 j I → P.w392824 S →
    w148381 g I (bound S (1 + ε) (1 + ε) B)

def w036227 (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) j (y : Fin n → P.C.v294081) (χ : Fin n → w801563 j →ₐ[F] F) S, finrank ℚ F ≤ r →
  P.C.w236986 = g → w877088 P.x j → Function.Injective y → (P.Δ : Set P.C.X) = .range (fun i => (y i).v903378) →
  (∀ i, w078688 j (y i) (χ i)) → P.w392824 S → ∃ χ' : Fin n → v973109 (w801563 j) E →ₐ[E] E, w262729 χ χ' ∧
    ∀ m : ℕ, 0 < m → w375980 m χ' (m * finrank F E * bound S (1 + ε) (1 + ε) B)

def w341530 (n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) u f (α : Fin n → E) S, finrank ℚ F ≤ r → P.w990958 u f →
  f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i)) → P.w392824 S → w266979 α / finrank F E ≤ bound S a b B

def w814531 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ c < (1 : ℝ), ∀ c' B, ¬ w341530 n 1 c c' B ∧ ¬ w341530 n n c' c B

def w014805 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ g : ℕ, 0 < g → ∃ P : Pair F, P.C.w236986 = g ∧ P.v838020 = 2) ∧ ∀ P : Pair F, 0 < P.C.w236986 → ∃ S, P.w392824 S

end w439130.w285463
