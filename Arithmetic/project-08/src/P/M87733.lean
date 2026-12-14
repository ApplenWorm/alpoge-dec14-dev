module
public import P.M70309

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.Core
open w351061 NumberField Height MvPolynomial w439130.V w439130.V.w618655

def w895979 : Prop := ∀ (U T F : Type) [Field F] (c : U → F) (H : MvPolynomial (U ⊕ T) ℤ), H ≠ 0 →
  aeval (Sum.elim (fun j => C (c j)) X) H ≠ (0 : MvPolynomial T F) ∨
    ∃ h : MvPolynomial U ℤ, h ≠ 0 ∧ (∀ g, v992012 g H → v992012 g h) ∧ aeval c h = 0

def w094731 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : v750023 σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.v074912 g → S.w588642 c t →
  ∀ H : MvPolynomial (S.U ⊕ S.T) ℤ, v992012 g H → aeval (S.v456095 c t) H = 0 →
    aeval (Sum.elim (fun j : S.U => C (c j)) X) H ≠ (0 : MvPolynomial S.T F) →
    ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G g) ∧ S'.w588642 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧ S'.T.card < S.T.card

def w672225 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : v750023 σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.v074912 g → S.w588642 c t →
  ∀ h : MvPolynomial S.U ℤ, h ≠ 0 → v992012 g h → aeval (fun j : S.U => c j) h = 0 →
    ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G g) ∧ S'.w588642 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧ S'.T = S.T ∧
      S'.U.card < S.U.card

def w049827 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : v750023 σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.v074912 g → S.w588642 c t →
  ∀ r : ℝ, (w739731 g r fun i : S.T => t i) → ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G g) ∧ S'.w588642 c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def w691894 : Prop := v633830.v468098 → ∀ G G', Lift G G' → w094731 G'
def w167963 : Prop := v633830.v468098 → ∀ G G', Lift G G' → w672225 G'
def w878939 : Prop := v633830.v468098 → ∀ G G', Lift G G' → w049827 G'

end w439130.v262029.w374723.Core
