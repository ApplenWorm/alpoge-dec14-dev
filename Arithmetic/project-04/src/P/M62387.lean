import P.M44363
import P.M26075
import P.M73618

open scoped NNReal BigOperators
noncomputable section
namespace w439130.v298554
open E w357961 w357961.w075803 MvPolynomial v896959
open w357961.w560388 (w689164 w816080)

def w731778 (F : ℕ → ℕ → ℕ) : Prop := ∀ (T : w673368) (a : ℕ), T.v855993 → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι ≤ a → T.n ≤ a → w555833 T (F a T.k) (F a T.k)

def w877623 (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → C ι κ φ n s k (F a k) (F a k)

def w035431 : Prop := ∀ F, w731778 F → w877623 w157367 (w262951 F)

def w192611 : Prop := ∀ F, w877623 w157367 F → w877623 v285448 (w935577 F)

def w456378 : Prop := ∀ B, w877623 v285448 B → ∀ d t : ℕ, w351061.w588642 d (1 / (t + 1)) (w289005 B d t)

def w980052 : Prop :=
  ∀ d t : ℕ, w636332 d t < w351061.w719260 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1)

def w146145 : Prop := ∀ n A x : ℕ, A < w351061.w719260 3 x → w351061.w588642 1 (1 / (n + 1)) A →
  w351061.w481361 (1 / (n + 1)) (w351061.w719260 4 (x + 1) : ℕ)

end w439130.v298554
