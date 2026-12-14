module
public import P.M58571
public import P.M95130

@[expose] public section

namespace w439130.w409989

open w351061 w387988 Polynomial

def w847261 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree →
    ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
      (w723038 S (f.eval m).natAbs : ℝ) ≤ C * |(m : ℝ)| ^ (1 + ε)

def w009739 : Prop :=
  ∀ (S : Finset ℕ) (k : ℕ), 0 < k → w856042 k * w723038 S k ≤ (∏ p ∈ S with p.Prime, p) * k

def w405944 : Prop :=
  ∀ f : ℤ[X], ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 → |((f.eval m : ℤ) : ℝ)| ≤ C * |(m : ℝ)| ^ f.natDegree

def w663091 : Prop := w009739 → w405944 → w966583 → w847261

end w439130.w409989
