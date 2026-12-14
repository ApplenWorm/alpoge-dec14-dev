import P.M36243

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

def w158038 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (v608917 p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (w927159 n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : v608917 p) (z' : w056039 ι Unit s → v608917 p), m * z' w568198 = 1 →
    w546075 p n s (w093005 k) z' (w126728 n k τ E ρ u) (w829441 s) g (w716883 n k τ u) (w451514 k γ) →
    w546075 p n s k (fun l => m ^ w927159 n k τ l * z' (Sum.inl l)) ρ u g τ γ

def w644991 : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : v608917 p)

end w439130.w906888.w735106
