import P.M04642
import P.M42872

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381
open w357961.w560388 (w689164 w850890)

def w205401 : Prop := w852828 → w609834 → w600693 → w832637 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι)
    (x : v167553 ι Unit s k) (N : ℝ) (dp : w996845 ι s (w067630 ι n s k) → w534253 ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    w468242 k < p → (w468242 k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → w551207 x dq →
    E.w017769 (w834666 ι κ Unit n s k x) (w957111 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl)) dp (1 / (w468242 k : ℝ)) →
    ∀ i : Fin s, w957111 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl) (w922546 κ n i) (w120647 κ n x i) ≤ w769371 k s i / w468242 k

def w747823 : Prop := w852828 → w777653 → w609834 → w600693 → w292731 → w205401 → w832637 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : v167553 ι Unit s k) (N : ℝ)
    (dp : w996845 ι s (w067630 ι n s k) → w534253 ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    w468242 k < p → (w468242 k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → w551207 x dq →
    E.w017769 (w834666 ι κ Unit n s k x) (w957111 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl)) dp (1 / (w468242 k : ℝ)) →
    w313708 x (fun j _ => g j) τ γ → w546075 p n s k z ρ pl g τ γ

end w439130.w906888.v285448
