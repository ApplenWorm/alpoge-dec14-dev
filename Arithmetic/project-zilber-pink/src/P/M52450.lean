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

theorem w828995 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) (i : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ w502884 K M v α i) (w507174 : v089970 K M (v.adicCompletion K) σ x - x ∈ w502884 K M v α (i + 1)) :
    ∃ y ∈ w502884 K M v α i, x - ∑ τ : Gal(M/K), v089970 K M (v.adicCompletion K) τ y ∈ w502884 K M v α (i + 1) := by
  classical
  obtain ⟨B, hB, w119982⟩ := w118398 (v := v) α hα
  set c := B.repr x with hc
  have w254425 : ∀ ρ τ : Gal(M/K), v089970 K M (v.adicCompletion K) ρ (B τ) = B (ρ * τ) := by
    intro ρ τ
    rw [hB, hB, w554058, AlgEquiv.mul_apply]
  have hact : v089970 K M (v.adicCompletion K) σ x = ∑ ρ : Gal(M/K), c (σ⁻¹ * ρ) • B ρ := by
    conv_lhs => rw [← B.sum_repr x]
    rw [map_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft σ) (fun ρ => c (σ⁻¹ * ρ) • B ρ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, w254425]
    simp [Equiv.coe_mulLeft, inv_mul_cancel_left, hc]
  have w430188 : ∀ ρ : Gal(M/K), B.repr (v089970 K M (v.adicCompletion K) σ x) (σ * ρ) = c ρ := by
    intro ρ
    rw [hact, B.repr_sum_self]
    simp
  have h1 : ∀ ρ : Gal(M/K), Valued.v (c ρ - c (σ * ρ)) ≤ w419925 (i + 1) := by
    intro ρ
    have := (w119982 (i + 1) _).1 w507174 (σ * ρ)
    rw [map_sub, Finsupp.sub_apply, w430188] at this
    exact this
  have w462571 : ∀ k : ℕ, Valued.v (c (σ ^ k) - c 1) ≤ w419925 (i + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : c (σ ^ (k + 1)) - c 1 = -(c (σ ^ k) - c (σ * σ ^ k)) + (c (σ ^ k) - c 1) := by
        rw [pow_succ']; ring
      rw [e1]
      refine Valuation.map_add_le _ ?_ ih
      rw [Valuation.map_neg]
      exact h1 _
  have w264725 : ∀ τ : Gal(M/K), Valued.v (c τ - c 1) ≤ w419925 (i + 1) := by
    intro τ
    have hτ : τ ∈ Submonoid.powers σ := (mem_powers_iff_mem_zpowers).2 (hσ τ)
    obtain ⟨k, rfl⟩ := hτ
    exact w462571 k
  have hsum : ∑ τ : Gal(M/K), v089970 K M (v.adicCompletion K) τ (c 1 • B 1) =
      ∑ τ : Gal(M/K), (fun _ => c 1) τ • B τ := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, w254425, mul_one]
  refine ⟨c 1 • B 1, ?_, ?_⟩
  · rw [w119982]
    intro τ
    rw [map_smul, B.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact (w119982 i x).1 hx 1
    · simp
  · rw [hsum, w119982]
    intro τ
    rw [map_sub, Finsupp.sub_apply, B.repr_sum_self]
    exact w264725 τ

end v349236

end w836705

end w507089

end v648205
