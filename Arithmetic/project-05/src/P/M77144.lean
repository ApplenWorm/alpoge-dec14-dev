module
public import P.M05909

@[expose] public section

namespace w387988

open w351061

def w629289 (g N : ℕ) : ℕ := ((Nat.digits g N).filter (· ≠ 0)).length

def w892899 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ κ C : ℝ, ∀ N : ℕ, 0 < N → N.Coprime g →
    w629289 g N ≤ k → (N : ℝ) ≤ C * (w856042 N : ℝ) ^ κ

def w558803 : Prop := w872632 → w892899

def w912654 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ Q : ℕ, ∀ N y q : ℕ, N.Coprime g → w629289 g N ≤ k →
    2 ≤ y → N = y ^ q → q ≤ Q

def w956185 : Prop := w872632 → w912654

def w417662 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → N.Coprime g →
    w629289 g N ≤ k → ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ c * Real.log N ≤ p

def w557960 : Prop := w872632 → w417662

def w182961 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ N : ℕ, ∃ (E : Finset ℕ) (d : ℕ → ℕ), E.card = w629289 g N ∧
    (∀ i ∈ E, 0 < d i ∧ d i < g) ∧ N = ∑ i ∈ E, d i * g ^ i

def w666002 : Prop := w872632 → w182961 → w892899

def w359933 : Prop := w892899 → w912654

def w997819 : Prop := w892899 → w417662

end w387988
