module
public import P.M94625
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

namespace w387988.w007212

open w351061 w387988.w304991 WeierstrassCurve

def w625010 (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) : Set (ℤ × ℤ) :=
  {q | w102580 q.1 q.2 ∧ w160820 q.1 q.2 ≠ 0 ∧ (w481203 f q.1 q.2 : ℝ) ≤ X}

def w462092 (C : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, w551861 f → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X →
    (w625010 f X).Finite ∧
    |((w625010 f X).ncard : ℝ) - w199487 f * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))

def w042421 : Prop :=
  ∀ K C : ℕ → ℕ, w043280 K → w381151 C →
    w462092 (w260675 (w816018 K C) (w768112 (w816018 K C)))

def w653225 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, w551861 f →
    Multipliable (fun p : Nat.Primes => w009727 f p) ∧ 0 < w199487 f

def w375765 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → (w979476 X).Finite ∧
    |((w979476 X).ncard : ℝ) - w813294 * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))

def w726343 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (w979476 X).Finite ∧
    |((w979476 X).ncard : ℝ) - w813294 * X ^ ((5 : ℝ) / 6)| ≤
      C * X ^ ((5 : ℝ) / 6 - 1 / 3240 + ε)

def w550114 : Prop :=
  0 < w813294 ∧ (∀ X : ℝ, (w979476 X).Finite) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun X : ℝ => ((w979476 X).ncard : ℝ))
      fun X : ℝ => w813294 * X ^ ((5 : ℝ) / 6)

def w307264 : Prop :=
  ∀ K C : ℕ → ℕ, w043280 K → w381151 C →
    w375765 (w260675 (w816018 K C) (w768112 (w816018 K C)))

def w445234 : Prop := w705132 → w083737 → w726343

def w239258 : Prop := w705132 → w083737 → w550114

def w990686 : Prop :=
  ∀ K C : ℕ → ℕ, Computable K → Computable C →
    Computable (w260675 (w816018 K C) (w768112 (w816018 K C)))

def w047166 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∃ (W : WeierstrassCurve ℤ_[p]) (κ : w594332), w990196 W E ∧ w727919 W κ

def w747375 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∀ (W W' : WeierstrassCurve ℤ_[p]) (κ κ' : w594332), w990196 W E → w990196 W' E →
      w727919 W κ → w727919 W' κ' → κ = κ' ∧ W.Δ.valuation = W'.Δ.valuation

def w630337 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∀ (W : WeierstrassCurve ℤ_[p]) (κ : w594332), w990196 W E → w727919 W κ →
      w171622 E + κ.w514445 = W.Δ.valuation + 1

def w468904 : Prop :=
  ∀ A B : ℤ, w102580 A B → w160820 A B ≠ 0 →
    v579723 (w923474 A B) = w481203 w943603 A B

end w387988.w007212
