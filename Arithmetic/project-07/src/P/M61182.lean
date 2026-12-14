module
public import P.M52396
public import P.M84898
public import P.M09773
public import P.M07829

@[expose] public section

noncomputable section

namespace w439130.w642147

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def w011866 : Prop :=
  ∀ (m : ℕ) (L : ℕ → Type) [∀ j, Field (L j)] [∀ j, CharZero (L j)] (ρ : ∀ j, Fin m → L j) (U : Ultrafilter ℕ),
    ∃ P₀ : Ideal (MvPolynomial (Fin m) ℚ), P₀.IsPrime ∧ (∀ G, G ∈ P₀ ↔ ∀ᶠ j in U, aeval (ρ j) G = 0) ∧
      ∀ᶠ j in U, ∀ G ∈ P₀, aeval (ρ j) G = 0

def w381934 : Prop :=
  ∀ (k n : ℕ) (P₀ : Ideal (MvPolynomial (Fin (k + 1)) ℚ)) (q : MvPolynomial (Fin (k + n + 1)) ℚ), P₀.IsPrime →
    q ∉ Ideal.map (rename (w512744 (n := n))) P₀ →
    ∃ (G₀ : MvPolynomial (Fin (k + 1)) ℚ) (D : ℕ), G₀ ∉ P₀ ∧
      ∀ (L : Type) [Field L] [CharZero L] (ρ : Fin (k + 1) → L), (∀ G ∈ P₀, aeval ρ G = 0) → aeval ρ G₀ ≠ 0 →
        ∀ Z : Finset L, D < Z.card → ∃ x : Fin n → L, (∀ i, x i ∈ Z) ∧ aeval (w802733 ρ x) q ≠ 0

def w512633 : Prop :=
  ∀ (N k e : ℕ) (κ : ℝ), w772194 N (k + 2) → ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ C : ℝ, ∃ C' : ℝ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, w065634 ρ →
      ∀ (x₀ : L) (x : Fin (n + 1) → L), w941099 ρ x₀ ≠ 0 →
        (∀ i, w941099 ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * w941099 ρ x₀ = w941099 ρ (x i)) ∧
          logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
          log |(discr L : ℝ)| ≤ κ * (logHeight₁ (x i) + w127683 ρ + e)) →
        ∑ i, w937487 ρ (x i) ≤ w341241 (w544684 ρ ∪ ⋃ i, w600003 ρ (x i)) +
          ε * logHeight (w802733 ρ x) + log |(discr L : ℝ)| + e * C →
        logHeight₁ (x 0) ≤ C'

def w673661 : Prop :=
  w354603 → w994334 → w006519 → w439130.V.v992012.w567725 →
    w439130.w203918.w762147 → w512633

def w532478 : Prop :=
  w961394 → w011866 → w381934 → w512633 → w439130.w165611.v286976 →
    ∀ (N k e : ℕ) (κ : ℝ), w772194 N (k + 2) → w399436 N k e κ

end w439130.w642147
