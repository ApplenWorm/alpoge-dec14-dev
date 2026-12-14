module
public import P.M53567
public import P.M77324

@[expose] public section

namespace w387988

open Polynomial w703637

def w545475 (K : ℕ → ℕ → ℕ → ℕ) (d H : ℕ) : ℕ :=
  2 * w146181 K d H 2 + 4

def w240594 (d H : ℕ) : ℕ := 16 * 4 ^ (2 * w493095 d H)

open scoped Classical in
def w550294 (N₀ D : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) → ∀ N : ℕ, N₀ f.natDegree H ≤ N →
      (N : ℝ) / D f.natDegree H ≤
        ((Finset.Icc 1 N).filter fun n : ℕ ↦ w074685 2 (f.eval (n : ℤ))).card

def w082134 (N₀ D : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
      ∀ N : ℕ, N₀ f.natDegree H ≤ N → ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 N ∧
        (N : ℝ) / D f.natDegree H ≤ s.card ∧ (∀ n ∈ s, f.eval (n : ℤ) ≠ 0) ∧
          ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ¬ IsSquare (f.eval (m : ℤ) * f.eval (n : ℤ))

def w148810 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, w773907 (w537312 K) →
    w381551 →
      w082134 (w545475 K) fun d H ↦ d * w240594 d H

def w329246 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, w773907 (w537312 K) →
    w381551 →
      w550294 (w545475 K) w240594

def w386715 : Prop :=
  ∀ N₀ D : ℕ → ℕ → ℕ, w550294 N₀ D →
    w082134 N₀ fun d H ↦ d * D d H

theorem w535290 (hL : w329246)
    (hQ : w386715) : w148810 :=
  fun K hI hD ↦ hQ _ _ (hL K hI hD)

end w387988
