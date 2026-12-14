module
public import P.M21419
public import P.M73549

@[expose] public section

namespace w387988

open Real

def w186511 (C : ℝ) : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
    |Real.log ‖w026787 A B v‖ - 4 * Real.log ‖v‖| ≤ C * w444119 A B

def w789631 (C : ℝ) : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    j ≤ m → (∀ b, v b ≠ 0) →
      Real.log |((w103294 A B j v).det : ℝ)| ≤ Real.log ((4 ^ j).factorial : ℝ) +
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖(w026787 A B)^[m] (v b)‖ +
          3 * j * C * w444119 A B)

def w664018 (C : ℝ) : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → w131508 A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b ↦ (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ w160820 A B ∧
          ∀ b (i : ℕ), ¬ w116991 p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, w633609 (P b) + C * 4 ^ j * j * w444119 A B

def w647278 (C : ℝ) : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B →
    w444119 A B / 20 - C ≤ ∑ p ∈ w284169 A B, Real.log p

def w730266 (c J₀ : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B → J₀ ≤ w444119 A B →
    ∀ P : w131508 A B, ¬ IsOfFinAddOrder P → c * w444119 A B ≤ w633609 P

def w361154 (H : ℕ) : ℕ := (w072140 (1 + w004530 * H) + 1) ^ 2

def w090875 (g : ℕ → ℕ) : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ H : ℕ, w444119 A B ≤ H →
    ∀ P : w131508 A B, ¬ IsOfFinAddOrder P → 1 / (g H : ℝ) ≤ w633609 P

def w199159 (N : ℕ) : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B →
    ∀ P : w131508 A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def w595372 (C : ℝ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    ∃ A B : ℤ, w160820 A B ≠ 0 ∧ w102580 A B ∧
      Real.log |(W.Δ : ℝ)| ≤ Real.log |(w160820 A B : ℝ)| + C ∧
      ∃ e : (W.baseChange ℚ).toAffine.Point ≃+ w131508 A B, ∃ a b : ℚ, a ≠ 0 ∧
        ∀ (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y), ∃ (y' : ℚ)
          (h' : (w923474 A B).toAffine.Nonsingular (a * x + b) y'),
          e (.some x y h) = .some (a * x + b) y' h'

def w358237 : Prop := w186511 w240736

def w057949 : Prop :=
  w003640 → w657579 → w648901 → w186511 w240736 →
    w428677 w004530

def w887481 : Prop :=
  w186511 w240736 → w648901 → w789631 w240736

def w128735 : Prop :=
  w003640 → w657579 → w648901 → w789631 w240736 →
    w550305 → w941190 → w759418 → w781043 →
      w664018 w768326

def w040871 : Prop :=
  ∀ K : ℕ, w168928 (1 / 50) K → w647278 (w910806 K)

def w308025 : Prop :=
  ∀ K : ℕ, w101506 → w664018 w768326 → w459879 → w050703 →
    w647278 (w910806 K) →
      w730266 (1 / (w735774 : ℝ)) (w891171 K)

def w502032 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ H : ℕ, ∀ s : Finset (w131508 A B),
    (∀ P ∈ s, P.naiveHeight ≤ H) → s.card ≤ w072140 H

def w401601 : Prop :=
  w428677 w004530 → w101506 → w502032 →
    w090875 w361154

def w742634 : Prop :=
  ∀ K : ℕ, w730266 (1 / (w735774 : ℝ)) (w891171 K) →
    w090875 w361154 → w615107 (w685127 K)

def w818212 : Prop :=
  ∀ K : ℕ, w902613 → w428677 w004530 → w664018 w768326 →
    w524345 → w459879 → w050703 →
      w647278 (w910806 K) → w502032 →
        w199159 (w492698 K)

def w760700 : Prop :=
  ∀ N : ℕ, w011803 → w691602 → w199159 N →
    w018761 N

def w174989 : Prop :=
  ∀ N : ℕ, w657579 → w018761 N →
    w084473 (2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1)

def w584978 : Prop :=
  ∀ c D τ : ℕ, w157527 c → w615107 (1 / (D : ℝ)) →
    w428677 w004530 → w200687 → w101506 →
      w084473 τ →
        w613713 (max (4 * (c + w004530) * D + 1) (τ ^ 2))

def w785851 : Prop :=
  ∀ c : ℝ, w615107 c → w670415 (c / 6)

def w857371 : Prop :=
  w880273 → w598862 → w595372 (12 * Real.log 36)

def w792127 : Prop :=
  ∀ c : ℝ, w615107 c → w595372 (12 * Real.log 36) → w730848 →
    w308018 → w003614 (c / 78)

end w387988
