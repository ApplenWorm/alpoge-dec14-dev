module
public import P.M76883
public import P.M67258
public import P.M86982

@[expose] public section

noncomputable section
namespace w439130.w979832.w424628

def w231557 (K : ℕ → ℕ) : Prop := ∀ n s : ℕ, 1 ≤ s → ∀ (m : ℤ) (T : Finset (Fin 3 → ℤ)),
  (∀ y ∈ T, (∀ i, 3 * |y i| ≤ s) ∧ w477074 s (y 0) (y 1) (y 2) = m ∧
    ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ s ∧ ∀ i, (p : ℤ) ∣ y i)) →
      (T.card : ℝ) ≤ K n * (s : ℝ) ^ (1 / (n + 1) : ℝ)

def w786957 : Prop := ∀ K : ℕ → ℕ, w231557 K →
  w017246 fun n => 8 * w124985 n * K (2 * n + 1)

end w439130.w979832.w424628
