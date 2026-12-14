import Mathlib
set_option autoImplicit false

noncomputable section
namespace w258468.w198629.Y
open MvPolynomial
variable {Ω k σ : Type} [Field Ω] [Field k] [Algebra Ω k]
theorem v989340 (A : MvPolynomial σ k) : ∃ (n : ℕ) (u : Fin n → k) (B : Fin n → MvPolynomial σ Ω), LinearIndependent Ω u ∧
    (∀ i, (B i).totalDegree ≤ A.totalDegree) ∧ A = ∑ i, C (u i) * map (algebraMap Ω k) (B i) := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Submodule Ω k, U = Submodule.span Ω ((A.support.image fun α => A.coeff α : Finset k) : Set k) := ⟨_, rfl⟩
  haveI : FiniteDimensional Ω U := hU ▸ FiniteDimensional.span_finset Ω _
  have mem : ∀ α, A.coeff α ∈ U := fun α => by
    by_cases h : α ∈ A.support
    · exact hU ▸ Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
    · rw [notMem_support_iff.1 h]; exact U.zero_mem
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (Module.finrank Ω U)) Ω U) := ⟨Module.finBasis Ω U⟩
  obtain ⟨r, hr⟩ : ∃ r : (σ →₀ ℕ) → Fin (Module.finrank Ω U) → Ω, ∀ α i, r α i = b.repr ⟨A.coeff α, mem α⟩ i := ⟨_, fun _ _ => rfl⟩
  have w575353 : ∀ α, α ∉ A.support → ∀ i, r α i = 0 := fun α h i => by
    have : (⟨A.coeff α, mem α⟩ : U) = 0 := Subtype.ext (notMem_support_iff.1 h)
    rw [hr, this, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have w010438 : ∀ i β, (∑ α ∈ A.support, monomial α (r α i)).coeff β = r β i := fun i β => by
    rw [coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (w575353 β h i).symm
  refine ⟨_, fun i => (b i : k), fun i => ∑ α ∈ A.support, monomial α (r α i), b.linearIndependent.map' U.subtype (Submodule.ker_subtype U), fun i => ?_, MvPolynomial.ext _ _ fun β => ?_⟩
  · exact (totalDegree_finset_sum _ _).trans (Finset.sup_le fun α h => (totalDegree_monomial_le _ _).trans (le_totalDegree h))
  · rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map, w010438]
    calc A.coeff β = ((∑ i, r β i • b i : U) : k) := by
          simp only [hr]
          exact (congrArg Subtype.val (b.sum_repr ⟨A.coeff β, mem β⟩)).symm
      _ = ∑ i, (b i : k) * algebraMap Ω k (r β i) := by
          rw [AddSubmonoidClass.coe_finset_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul, Algebra.smul_def, mul_comm]
theorem w268712 {n : ℕ} {u : Fin n → k} (li : LinearIndependent Ω u) (B : Fin n → MvPolynomial σ Ω) (x : σ → Ω) :
    eval (algebraMap Ω k ∘ x) (∑ i, C (u i) * map (algebraMap Ω k) (B i)) = 0 ↔ ∀ i, eval x (B i) = 0 := by
  have e : eval (algebraMap Ω k ∘ x) (∑ i, C (u i) * map (algebraMap Ω k) (B i)) = ∑ i, eval x (B i) • u i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C, ← map_eval, Algebra.smul_def, mul_comm]
  rw [e]
  exact ⟨fun h => Fintype.linearIndependent_iff.1 li _ h, fun h => Finset.sum_eq_zero fun i _ => by rw [h i, zero_smul]⟩
end w258468.w198629.Y
