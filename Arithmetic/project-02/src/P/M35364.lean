import P.M55608

noncomputable section
namespace w439130.w285463
open w705092 Module NumberField Polynomial

def Pair.w850296 {F : Type} [Field F] [NumberField F] (P : Pair F) (h : ℝ) : Prop :=
  (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] u f (n : ℕ) (α : Fin n → E), P.w990958 u f →
    f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i)) →
      w266979 α ≤ finrank ℚ E * h) ∧
  ∀ j I, 0 < P.C.w236986 → w877088 P.x j → P.v450328 j I → w148381 P.C.w236986 I (finrank ℚ F * h)

def w695204 (g n : ℕ) (Q : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℝ → ℝ → Prop) : Prop :=
  ∀ (Φ : w945100) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ),
    w440953 Φ.π Φ.v222264 → 0 < k → v381033 Φ.v222264 s r k → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F]
      (P : Pair F) (w : ℝ), P.C.w236986 = g → Φ.w749004 s r k n P w → Q P w c

def w871506 : Prop := ∀ g n, 2 < 2 * g + n → w695204 g n fun P w c => ∀ h, P.w850296 h → w ≤ h + c

def w376205 : Prop := ∀ g n, 2 < 2 * g + n → w695204 g n fun P w c => P.w850296 (w + c)

def w245319 (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F), finrank ℚ F ≤ s →
  P.C.w236986 + P.v838020 ≤ s → P.w850296 ((1 + 1 / (s + 1)) * P.v579723 + G s)

def w369725 (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, w847648 γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.w236986 = γ →
    P.v838020 = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.v579723 + G s + c

end w439130.w285463
