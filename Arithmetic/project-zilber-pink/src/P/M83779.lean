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

theorem w885325 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) (i : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ w502884 K M v α i)
    (w592256 : ∑ τ : Gal(M/K), v089970 K M (v.adicCompletion K) τ x ∈ w502884 K M v α (i + 1)) :
    ∃ y ∈ w502884 K M v α i, x - (y - v089970 K M (v.adicCompletion K) σ y) ∈ w502884 K M v α (i + 1) := by
  classical
  obtain ⟨B, hB, w119982⟩ := w118398 (v := v) α hα
  have hact : ∀ ρ τ : Gal(M/K), v089970 K M (v.adicCompletion K) ρ (B τ) = B (ρ * τ) := by
    intro ρ τ
    rw [hB, hB, w554058, AlgEquiv.mul_apply]
  have hxi : ∀ τ, Valued.v (B.repr x τ) ≤ w419925 i := (w119982 i x).1 hx
  set S : v.adicCompletion K := ∑ τ, B.repr x τ with hS
  have hsum : ∑ ρ : Gal(M/K), v089970 K M (v.adicCompletion K) ρ x = S • ∑ μ, B μ := by
    conv_lhs => rw [← B.sum_repr x]
    simp only [map_sum, map_smul, hact]
    rw [Finset.sum_comm, hS, Finset.sum_smul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
  have w970961 : Valued.v S ≤ w419925 (i + 1) := by
    have h1 := (w119982 (i + 1) _).1 w592256 1
    rw [hsum] at h1
    simpa [Finsupp.single_apply] using h1
  have hk : ∀ τ : Gal(M/K), ∃ k : ℕ, σ ^ k = τ := fun τ =>
    (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (hσ τ))
  choose k hk using hk
  set Y := ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ j) with w850221
  have hY : v089970 K M (v.adicCompletion K) σ Y =
      ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)) := by
    simp only [w850221, map_sum, map_smul, hact, pow_succ']
  have w424931 : ∀ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ j) -
      ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)) =
      B.repr x τ • B 1 - B.repr x τ • B τ := by
    intro τ
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun j => B.repr x τ • B (σ ^ j)),
      pow_zero, hk τ]
  have key : x - (-Y - v089970 K M (v.adicCompletion K) σ (-Y)) = S • B 1 := by
    rw [map_neg, hY]
    calc x - (-Y - -∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)))
        = x + (Y - ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1))) := by abel
      _ = x + ∑ τ, (B.repr x τ • B 1 - B.repr x τ • B τ) := by
        rw [w850221, ← Finset.sum_sub_distrib]
        simp only [w424931]
      _ = S • B 1 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← hS, B.sum_repr]
        abel
  refine ⟨-Y, ?_, ?_⟩
  · refine neg_mem (sum_mem fun τ _ => sum_mem fun j _ => ?_)
    apply AddSubgroup.subset_closure
    refine ⟨B.repr x τ, σ ^ j, hxi τ, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · rw [key]
    apply AddSubgroup.subset_closure
    refine ⟨S, 1, w970961, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end v349236

end w836705

end w507089

end v648205
