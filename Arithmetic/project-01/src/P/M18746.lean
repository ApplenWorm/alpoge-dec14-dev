import Mathlib

namespace w675311.D.w276988

theorem w050328 {K R : Type} [Field K] [Field R] [Algebra K R] (V : ValuationSubring R) (γ : R ≃ₐ[K] R) (e : ℕ)
    (h : ∀ w, ∃ c, V.valuation w = V.valuation (algebraMap K R c)) (i : ∀ w ∈ V, V.valuation (γ w - w) < 1) (p : γ ^ e = 1)
    (u : V.valuation (e : R) = 1) : γ = 1 := by
  have l : ∀ w, V.valuation w ≠ 0 → V.valuation (γ w - w) < V.valuation w := fun w n => by
    obtain ⟨c, q⟩ := h w
    have := i (w / algebraMap K R c) ((V.valuation_le_one_iff _).1 (by rw [map_div₀, ← q, div_self n]))
    rwa [map_div₀, γ.commutes, ← sub_div, map_div₀, ← q, div_lt_one₀ (zero_lt_iff.2 n)] at this
  refine AlgEquiv.ext fun a => sub_eq_zero.1 (by_contra fun n => ?_)
  replace n : V.valuation (γ a - a) ≠ 0 := (map_ne_zero _).2 n
  have s : ∑ k ∈ Finset.range e, ((γ ^ k) (γ a - a) - (γ a - a)) = -(e * (γ a - a)) := by
    have := Finset.sum_range_sub (fun k => (γ ^ k) a) e
    simp only [p, pow_succ, pow_zero, sub_self, AlgEquiv.mul_apply, ← map_sub] at this
    rw [Finset.sum_sub_distrib, this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, zero_sub]
  generalize γ a - a = b at n s
  have k : ∀ k, V.valuation ((γ ^ k) b - b) < V.valuation b := fun k => by
    induction k with
    | zero => simpa using zero_lt_iff.2 n
    | succ k ih =>
      have q := V.valuation.map_eq_of_sub_lt ih
      rw [pow_succ', AlgEquiv.mul_apply, ← sub_add_sub_cancel _ ((γ ^ k) b)]
      exact V.valuation.map_add_lt (q ▸ l _ (q ▸ n)) ih
  have := V.valuation.map_sum_lt n fun j (_ : j ∈ Finset.range e) => k j
  rw [s, Valuation.map_neg, map_mul, u, one_mul] at this
  exact lt_irrefl _ this

end w675311.D.w276988
