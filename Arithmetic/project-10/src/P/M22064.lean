module
public import P.M38960

@[expose] public section

namespace w387988.w007212

open w387988.w304991 MeasureTheory

def w946576 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V : ℝ, 0 ≤ V → ∀ m : ℕ, 1 ≤ m → ∀ A b : ℤ,
    |(({B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * w160820 A B ∧
        ((σ * w160820 A B : ℤ) : ℝ) ≤ V}.ncard : ℕ) : ℝ) - w304640 σ V A / m| ≤ 2

def w178412 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V : ℝ, 0 ≤ V →
    (∀ a : ℝ, 0 ≤ w304640 σ V a ∧ w304640 σ V a ≤ V ^ ((1 : ℝ) / 2)) ∧
    ∃ c : ℝ, MonotoneOn (w304640 σ V) (Set.Iic c) ∧ AntitoneOn (w304640 σ V) (Set.Ici c)

def w617711 : Prop :=
  ∀ (g : ℝ → ℝ) (M c : ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ M) → MonotoneOn g (Set.Iic c) →
    AntitoneOn g (Set.Ici c) → ∀ m : ℕ, 1 ≤ m → ∀ a l r : ℤ,
      |∑ A ∈ Finset.Icc l r with A ≡ a [ZMOD m], g A - (∑ A ∈ Finset.Icc l r, g A) / m| ≤ 4 * M

def w304358 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V Z : ℝ, 1 ≤ V → V ≤ Z → ∀ m : ℕ, 1 ≤ m → ∀ a b : ℤ,
    |(({q : ℤ × ℤ | q ∈ w866074 σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard : ℕ) :
        ℝ) - w521684 σ * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2| ≤
      8 * (Z ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6))

def w910034 : Prop :=
  w946576 → w178412 → w617711 → w595757 → w836406 → w748023 →
    w169936 → w304358

def w018133 : Prop :=
  ∀ V Z : ℝ, 0 < V → V ≤ Z → 1 ≤ Z → ∀ m : ℕ, 1 ≤ m → ∀ a b : ℤ, ∀ S : Finset (ℤ × ℤ),
    (∀ q : ℤ × ℤ, q ∈ S ↔ w160820 q.1 q.2 ≠ 0 ∧ ((|w160820 q.1 q.2| : ℤ) : ℝ) ≤ V ∧
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]) →
    |(S.card : ℝ) - w191135 * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2| ≤
      16 * (Z ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6))

def w283774 : Prop := w304358 → w836406 → w018133

def w804859 : Prop :=
  ∀ (m k l : ℕ) (φ : ℤ → ℤ → ℝ), w184382 m φ →
    ∑ a ∈ Finset.range (m * k), ∑ b ∈ Finset.range (m * l), φ a b =
      k * l * ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, φ a b

def w814231 : Prop :=
  ∀ (m n : ℕ) (φ ψ : ℤ → ℤ → ℝ), 1 ≤ m → 1 ≤ n → m.Coprime n → w184382 m φ →
    w184382 n ψ →
    w483467 (m * n) (fun A B => φ A B * ψ A B) = w483467 m φ * w483467 n ψ

def w066107 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n M : ℕ, 1 ≤ n → n ≤ M →
    w483467 (p ^ M) (fun A B => w869347 (w533418 p n A B)) =
      (1 - 1 / (p : ℝ)) / (p : ℝ) ^ n

def w371466 : Prop := w804859 → w066107

def w553599 : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∀ i j M : ℕ, i ≤ M → j ≤ M →
    w483467 (p ^ M) (fun A B => w869347 (w983924 p i j A B)) = 1 / (p : ℝ) ^ (i + j)

def w219400 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n M : ℕ, 1 ≤ n → n + 6 ≤ M →
    w483467 (p ^ M) (fun A B => w869347 (w592297 p n A B)) =
      (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (n + 5)

def w676609 : Prop := w804859 → w066107 → w219400

def w500745 : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3) → ∀ k M : ℕ, k ≤ M →
    w483467 (p ^ M)
        (fun A B => w869347 (w448887 p A B ∧ (p : ℤ) ^ k ∣ w160820 A B)) ≤
      (p : ℝ) ^ 12 / (p : ℝ) ^ k

def w505822 : Prop :=
  ∀ (R : Type) [CommSemiring R] (g : ℕ → ℕ → R), (∀ p, g p 0 = 1) → ∀ M : ℕ, M ≠ 0 →
    ∑ n ∈ M.divisors, n.factorization.prod g =
      ∏ p ∈ M.primeFactors, ∑ e ∈ Finset.range (M.factorization p + 1), g p e

end w387988.w007212
