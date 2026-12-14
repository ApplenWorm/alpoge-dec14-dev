module

public import P.M39426
public import P.M30458

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w477437

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w190116 {w : w883580.w178017} (x y : w.A.M.F) : w225675 x ≤ w225675 y + dist x y := by
  show dist x 0 ≤ dist y 0 + dist x y
  linarith [dist_triangle x y 0]

theorem w473373 {Γ Δ : Type} {Z : w131897 → Γ} (h : Loc Z) (f : Γ → Δ) : Loc fun o => f (Z o) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, ?_⟩
  intro x y hxy
  exact congrArg f (hI hxy)

theorem w733382 {Γ Δ : Type} (Z : w131897 → Γ) (f : Γ → Δ) : w704569 (fun o => f (Z o)) Z :=
  fun o o' h => by simp only [h]

theorem w824673 {w : w883580.w178017} {Γ Δ : Type} {Z : w131897 → Γ} (h : Loc Z) (f : Γ → Δ) (t : ℝ≥0) :
    v050344 Z (t • w851296 w.A.tow058570 fun o => f (Z o)) :=
  (w140289 Z).1.smul t _ (v050344.mono (w866599 (w473373 h f)) (w733382 Z f))

theorem w241898 {k : ℕ} (δ n : Fin (k + 1) → ℝ) {σ' ε T lo : ℝ} (hσ : 0 ≤ σ') (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (w971163 : 0 ≤ lo) (hlo : 4 * lo ≤ k * σ') (h1 : ∀ u : Fin k, δ u.castSucc = 1 + 3 * σ' * ε)
    (h2 : δ (Fin.last k) = 1 + 4 * lo * ε) (hn1 : ∀ u : Fin k, n u.castSucc ≤ δ u.castSucc + 2 * σ' * T)
    (hn2 : n (Fin.last k) ≤ δ (Fin.last k) + 2 * lo * T) :
    ∑ u, δ u ≤ ((k + 1 : ℕ) : ℝ) + 4 * k * σ' * ε ∧ ∑ u, n u ≤ ∑ u, δ u + 3 * k * σ' * T := by
  have w333905 : ∑ u, δ u = k * (1 + 3 * σ' * ε) + (1 + 4 * lo * ε) := by
    rw [Fin.sum_univ_castSucc, h2]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have en : ∑ u, n u ≤ ∑ u : Fin k, (δ u.castSucc + 2 * σ' * T) + (δ (Fin.last k) + 2 * lo * T) := by
    rw [Fin.sum_univ_castSucc]
    exact add_le_add (Finset.sum_le_sum fun u _ => hn1 u) hn2
  have w399194 : ∑ u : Fin k, (δ u.castSucc + 2 * σ' * T) = k * (1 + 3 * σ' * ε) + k * (2 * σ' * T) := by
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have w359820 : 4 * lo * ε ≤ k * σ' * ε := mul_le_mul_of_nonneg_right hlo hε
  have w099227 : 2 * lo * T ≤ k * σ' * T := by nlinarith
  push_cast
  constructor
  · rw [w333905]; nlinarith
  · rw [w399194, h2] at en
    rw [w333905]
    nlinarith

end w920300.v307400.w477437
