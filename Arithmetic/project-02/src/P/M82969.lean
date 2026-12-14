import P.M55608

noncomputable section
namespace w439130.w285463
open Module NumberField

structure w903946 : Type 1 extends w945100 where
  ν : ℕ
  ν' : ℕ
  s : Fin ν → X.functionField
  r : Fin ν' → X.functionField
  k : ℕ
  w649625 : w440953 π tow945100.v222264
  pos : 0 < k
  presentation : v381033 tow945100.v222264 s r k

def v875870 : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (Φ : Fin N → w903946), ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F), P.C.w236986 = g → P.v838020 = m → ∃ i w, (Φ i).w749004 (Φ i).s (Φ i).r (Φ i).k m P w

def w467316 (γ n : ℕ) (h : w769627) : Prop := ∀ Φ : w903946, ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w : ℝ), P.C.w236986 = γ → Φ.w749004 Φ.s Φ.r Φ.k (n - 1) P w → |h F P - w| ≤ c

def w738975 : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∃ h, w467316 γ n h ∧ ∀ h', w467316 γ n h' ↔
  ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.C.w236986 = γ → P.v838020 = n - 1 → |h' F P - h F P| ≤ c

def w083630 : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, w467316 γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.w236986 = γ → P.v838020 = n - 1 →
    h F P ≤ (1 + ε) * P.v579723 + C

def v497744 : Prop := ∀ (Φ Φ' : w903946) (g m : ℕ), 2 < 2 * g + m → ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w w' : ℝ), P.C.w236986 = g → Φ.w749004 Φ.s Φ.r Φ.k m P w →
    Φ'.w749004 Φ'.s Φ'.r Φ'.k m P w' → w ≤ w' + c

def w304701 (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, w467316 γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.w236986 = γ →
    P.v838020 = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.v579723 + G s + c

def w513719 : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, w847648 γ n h → w467316 γ n h

end w439130.w285463
