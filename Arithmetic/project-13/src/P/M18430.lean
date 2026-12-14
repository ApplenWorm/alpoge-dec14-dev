import P.M28530
import P.M98778

namespace w439130.w846084

def w858573 (r m N : ℕ) : ℕ := (r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)

def w892680 (d n M : ℕ) : ℕ := (n - 1).factorial * (2 * n * d * M + 1) ^ n

def w220699 (s m l : ℕ) : ℕ := w858573 2 m (2 * (8 * (m + 1) ^ 2 * (l + s)))

def w634447 (l : ℕ) : ℕ := w220699 (E.v692232.w929975 + 2) (E.v692232.w053105 l) l

end w439130.w846084

open MvPolynomial
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

def w756646 (d : ℕ) : Prop :=
  ∀ (n M p : ℕ) [Fact p.Prime], w892680 d n M < p →
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (θ : ℝ)
    (Q : v129527 K (w158898 d n)), 0 < θ → Q ∈ w271546 p _ K 1 (M * θ) →
    (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ w892680 d n M) →
        Q ∈ w084218 _ K (w664217 p K ω) 1 θ) → Q = 0

def w158538 (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : v129527 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ w271546 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) (w502878 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ w084218 dep K (w664217 p K fun l => eval z (Ξ l)) (w502878 T) θ'

def w142816 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] : Prop :=
  ∀ (r m N : ℕ) (Q : v129527 K (w158898 r (m + 1))) (γ : ℝ), 1 ≤ N → w858573 r m N < p → Q ≠ 0 →
      Q ∈ w548977 p _ K 1 γ → γ ≤ N →
    ∃ (h : MvPolynomial (Fin r) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ w858573 r m N ∧
      w199037 p _ K h ∈ w652669 p (2 * (r * m) + 1 + r) Q

def w711835 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], w142816 p K

def w647950 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p →
    ∃ P, P ≠ 0 ∧ P ∈ w516496 p K m r l (8 * (m + 1) ^ 2 : ℕ) s

def w874774 : Prop := ∀ s m l : ℕ, 0 < s → w647950 s m l →
    v896959.w117238 (s + 1) l m (w220699 s m l)

end w439130.w846084
