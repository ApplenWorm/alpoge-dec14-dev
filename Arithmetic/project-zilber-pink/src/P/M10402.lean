import Mathlib
import P.M16619

namespace v648205

namespace w507089

namespace w836705

namespace v349236

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private theorem w859569 (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ w502884 K M v α i → y ∈ w502884 K M v α j →
      x * y ∈ w502884 K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (a : Gal(M/K) → (v.adicCompletion K ⊗[K] M))
    (ha : ∀ τ, a τ ∈ w502884 K M v α i) (s : Finset Gal(M/K)) :
    (∏ τ ∈ s, (1 + a τ)) - (1 + ∑ τ ∈ s, a τ) ∈ w502884 K M v α (2 * i - c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert τ s hτ ih =>
    rw [Finset.prod_insert hτ, Finset.sum_insert hτ]
    have hS : (∑ σ ∈ s, a σ) ∈ w502884 K M v α i := AddSubgroup.sum_mem _ (fun σ _ => ha σ)
    have key : (1 + a τ) * (∏ σ ∈ s, (1 + a σ)) - (1 + (a τ + ∑ σ ∈ s, a σ)) =
        ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) + a τ * (∑ σ ∈ s, a σ) +
          a τ * ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) := by ring
    rw [key]
    refine add_mem (add_mem ih ?_) ?_
    · have h1 := hmul i i _ _ (ha τ) hS
      rw [show (2 : ℤ) * i - c = i + i - c by ring]
      exact h1
    · have h2 := hmul i (2 * i - c) _ _ (ha τ) ih
      exact w283728 α (by omega) h2

theorem w978348 (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ w502884 K M v α i → y ∈ w502884 K M v α j →
      x * y ∈ w502884 K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ w502884 K M v α i) :
    w225675 K M (v.adicCompletion K) (1 + x) - (1 + ∑ τ : Gal(M/K), v089970 K M (v.adicCompletion K) τ x) ∈
      w502884 K M v α (i + 1) := by
  have h := w859569 α c hmul i hi (fun τ => v089970 K M (v.adicCompletion K) τ x)
    (fun τ => w521856 α τ i x hx) Finset.univ
  have hn : w225675 K M (v.adicCompletion K) (1 + x) =
      ∏ τ : Gal(M/K), (1 + v089970 K M (v.adicCompletion K) τ x) := by
    simp only [w225675, map_add, map_one]
  rw [hn]
  exact w283728 α (by omega) h

end v349236

end w836705

end w507089

end v648205
