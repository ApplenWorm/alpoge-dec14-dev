module
public import P.M72228
public import P.M66928

@[expose] public section

namespace w387988

open w351061 w387988.w007212 Real WeierstrassCurve CongruenceSubgroup
open scoped Classical

def w515280 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
    W.baseChange ℚ = C • E ∧ w588313 W ∧ v579723 (W.baseChange ℚ) = v579723 E

def w146202 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    1 ≤ v579723 (W.baseChange ℚ) ∧ w445573 W ∣ v579723 (W.baseChange ℚ)

def w571087 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    v579723 (W.baseChange ℚ) ∣ 1728 * w445573 W

def w311478 {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) :
    Set (W.baseChange ℚ_[p]).toAffine.Point :=
  {P | ∀ x y h, P = .some x y h → ¬ (‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧
    ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1)}

noncomputable def w111975 {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) : ℕ :=
  (AddSubgroup.closure (w311478 W)).index

noncomputable def w283458 (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    w111975 (W.baseChange ℤ_[p])

def w093067 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    (∀ (p : ℕ) [Fact p.Prime], 1 ≤ w111975 (W.baseChange ℤ_[p]) ∧
      w111975 (W.baseChange ℤ_[p]) ≤ max 1 (padicValInt p W.Δ)) ∧
    w283458 W ≤ W.Δ.natAbs.divisors.card

def w906181 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → w481361 ε K → ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    w588313 W → ∀ N : ℕ, N = v579723 (W.baseChange ℚ) →
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ w707298 ε K N ^ 12 ∧
      w217776 W ≤ log (w707298 ε K N) ∧
      ∀ k : ℕ, 1 ≤ k → (w283458 W : ℝ) ≤ (2 * k) ^ 2 ^ k * w707298 ε K N ^ (12 / k : ℝ)

def w664447 : Prop :=
  w326980 → ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → w481361 ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W → ∀ N : ℕ, N = v579723 (W.baseChange ℚ) →
      ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), w868674 W L f ∧
        M ∣ 1728 * N ∧ N ∣ 1728 * M ∧ 1 ≤ c ∧ w486777 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        w822249 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ 10 ^ 18 * N * (9 + log N) ^ 6 * w707298 ε K N ^ 2

def w861041 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → w588313 W →
    ∃ (C : VariableChange ℤ_[p]) (κ : w594332), C.u = 1 ∧ w727919 (C • W.baseChange ℤ_[p]) κ

def w696498 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : w594332), W.Δ ≠ 0 → w727919 W κ →
    (∀ n, κ ≠ .w316087 n) → (p : ℤ_[p]) ∣ W.c₄ ∧ κ.w514445 + 1 ≤ W.Δ.valuation ∧
      W.Δ.valuation ≤ κ.w514445 + 1 + padicValNat p 1728

def w140895 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 →
    (AddSubgroup.closure (w311478 W) : Set _) = w311478 W

def w118949 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p]),
    w111975 (C • W) = w111975 W

def w214965 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x₁ y₁ x₂ y₂ : ℚ_[p]) (h₁ h₂) (r : ℝ),
    w022120 W 1 1 1 1 1 → ‖x₁‖ < 1 → ‖x₂‖ < 1 → 0 < r →
    (‖x₁ - x₂‖ ≤ r ∧ r ≤ ‖y₁ - y₂‖ ∨ ‖y₁ + y₂ + W.a₁ * x₁ + W.a₃‖ ≤ r ∧
      r ≤ ‖x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂‖) →
      (.some x₁ y₁ h₁ + .some x₂ y₂ h₂ : (W.baseChange ℚ_[p]).toAffine.Point) ∈ w311478 W

def w910917 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : w594332), W.Δ ≠ 0 → w727919 W κ →
    (∀ n, κ ≠ .w316087 n) → 1 ≤ w111975 W ∧ w111975 W ≤ min 4 κ.w514445

def w387377 : Prop := w118949 → w214965 → w910917

def w026289 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), w727919 W (.w316087 n) →
    1 ≤ w111975 W ∧ w111975 W ≤ max n 1

def w904854 : Prop := w118949 → w419614 → w026289

def w951654 : Prop :=
  w861041 → w696498 → w118949 → w910917 → w026289 →
    w093067

def w546309 : Prop :=
  v579723 (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℚ) = 11 ∧
    w283458 (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℤ) = 5

end w387988
