module
public import P.M93831
public import P.M61320
public import P.M85794

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

theorem w158483 (hH : w416668) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (ch : Finset σ) (q' w856897 : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (w856897 α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, w856897 α = w484347 Q A α) →
      (∀ α ∈ ch, (w856897 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, w131897 → ZMod (w856897 k.1))
      (X' : ∀ k : σ × Fin N, w131897 → ZMod (q' k.1)), w369767 (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.w726261 (Q j) (w.w300709 N J (w606825 ch X₁ E X'))
          (w.v017853 N (w887499 sc g) Ω (Q j) (A j) (w606825 ch X₁ E X')) -
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 ≤
      w.w726261 (Q j) (w.w300709 N J (w606825 ch X₁ E X'))
        ((w887499 sc g).toNNReal • w.w091211 ch X₁ E) := by
  obtain ⟨c1, h1⟩ := w135170 hH
  obtain ⟨c2, h2⟩ := w507721 hH
  refine ⟨max c1 c2, ?_⟩
  intro c' hc' w hw sc g S z hm σ _ _ N a q Ω _ hfr J ch q' w856897 _ _ m Q A hQ w869645 hA w815254 w854262 X₁ E X' hU j
  have e1 := h1 c' (le_trans (le_max_left _ _) hc') w hw sc g S z hm σ N a q Ω hfr J ch q' w856897 m Q A hQ w869645 hA
    w815254 w854262 X₁ E X' hU j
  have e2 := h2 c' (le_trans (le_max_right _ _) hc') w hw sc g S z hm σ N a q Ω hfr J ch q' w856897 m Q A hQ w869645 hA
    w815254 w854262 X₁ E X' hU j
  have hsplit : ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 =
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) + ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by ring
  rw [hsplit]
  linarith

end w920300
