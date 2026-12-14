module
public import P.M58571
public import P.M95130

@[expose] public section

namespace w439130.w409989

open w351061 w387988

def w778889 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (w769405 m : ℝ)) ≤ C * (n : ℝ) ^ (2 + ε)

def w760194 : Prop :=
  ∀ m : ℕ, 0 < m → w769405 m * w856042 m ^ 2 ≤ m ^ 2

def w750327 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ), w856042 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w856042 (f i)

def w868508 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((k : ℝ) - 1 - ε) ≤ w856042 (∏ m ∈ Finset.Ioc n (n + k), m)

def w940273 : Prop := w966583 → w868508

def w233178 : Prop :=
  w760194 → w750327 → w868508 → w778889

end w439130.w409989
