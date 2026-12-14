import Mathlib
import P.M19957
import P.M43182

namespace v648205

namespace w507089

namespace w836705

namespace v349236

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

private theorem w514540 [FiniteDimensional K M] [IsGalois K M] (y : F ⊗[K] M) :
    ∑ τ : M ≃ₐ[K] M, v089970 K M F τ y ∈ Set.range (algebraMap F (F ⊗[K] M)) := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul c m =>
    refine ⟨algebraMap K F (Algebra.trace K M m) * c, ?_⟩
    simp only [w554058]
    rw [← TensorProduct.tmul_sum, ← _root_.trace_eq_sum_automorphisms,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    refine ⟨a' + b', ?_⟩
    simp only [map_add, Finset.sum_add_distrib, ha', hb']

theorem w593063 [FiniteDimensional K M] [IsGalois K M] (x : F ⊗[K] M)
    (hx : ∀ τ : M ≃ₐ[K] M, v089970 K M F τ x = x) : ∃ c : F, x = algebraMap F (F ⊗[K] M) c := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : M, Algebra.trace K M n ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := (_root_.traceForm_nondegenerate K M).1 1 (fun n => by simpa using h n)
    exact one_ne_zero h1
  set m₀ : M := algebraMap K M (Algebra.trace K M n)⁻¹ * n with w910794
  have hm₀ : Algebra.trace K M m₀ = 1 := by
    rw [w910794, ← Algebra.smul_def, map_smul, smul_eq_mul, inv_mul_cancel₀ hn]
  have hsum : ∑ τ : M ≃ₐ[K] M, τ m₀ = 1 := by
    rw [← _root_.trace_eq_sum_automorphisms, hm₀, map_one]
  obtain ⟨c, hc⟩ := w514540 (K := K) (M := M) (F := F) (x * (1 ⊗ₜ[K] m₀))
  refine ⟨c, ?_⟩
  rw [hc]
  simp only [map_mul, hx, w554058]
  rw [← Finset.mul_sum, ← TensorProduct.tmul_sum, hsum, ← Algebra.TensorProduct.one_def, mul_one]

theorem w520612 [FiniteDimensional K M] [IsGalois K M] (x : F ⊗[K] M) :
    ∃ c : F, w225675 K M F x = algebraMap F (F ⊗[K] M) c := by
  classical
  apply w593063
  intro ρ
  unfold w225675
  rw [map_prod]
  simp only [← w963817]
  exact Fintype.prod_equiv (Equiv.mulLeft ρ) _ _ (fun _ => rfl)

end v349236

end w836705

end w507089

end v648205
