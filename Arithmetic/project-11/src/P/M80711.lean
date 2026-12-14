import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace w403962

private theorem w135401 {K U R ι : Type} [Field K] [AddCommGroup U]
    [Module K U] [Module.Finite K U] [AddCommGroup R] [Module K R] (st : ι → ℕ)
    (f : ι → U →ₗ[K] R) (W : ι → Submodule K R) (hW : ∀ n, Module.Finite K (W n))
    (hf : ∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) (s : Finset ι)
    (hs : ∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s) :
    Module.finrank K U ≤
      Module.finrank K ↥(⨅ n ∈ s, LinearMap.ker (f n)) + ∑ n ∈ s, Module.finrank K (W n) := by
  classical
  induction s using Finset.induction_on_max_value st with
  | empty =>
    rw [show (⨅ n ∈ (∅ : Finset ι), LinearMap.ker (f n)) = ⊤ by simp,
      finrank_top]
    simp
  | insert a s ha hmax ih =>
    have hs' : ∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s := fun n hn n' hlt =>
      (Finset.mem_insert.mp (hs n (Finset.mem_insert_of_mem hn) n' hlt)).resolve_left
        fun h => (hmax n hn).not_gt (h ▸ hlt)
    set V := ⨅ n ∈ s, LinearMap.ker (f n)
    let ψ := f a ∘ₗ V.subtype
    have hrange : Module.finrank K (LinearMap.range ψ) ≤ Module.finrank K (W a) := by
      have := hW a
      refine Submodule.finrank_mono ?_
      rintro _ ⟨⟨u, hu⟩, rfl⟩
      simp only [V, Submodule.mem_iInf, LinearMap.mem_ker] at hu
      refine hf a u fun n' hlt => hu n' ?_
      exact (Finset.mem_insert.mp (hs a (Finset.mem_insert_self a s) n' hlt)).resolve_left
        fun h => (h ▸ hlt).false
    have w441061 : Module.finrank K (LinearMap.ker ψ) =
        Module.finrank K ↥(⨅ n ∈ insert a s, LinearMap.ker (f n)) := by
      rw [← Submodule.finrank_map_subtype_eq, LinearMap.ker_comp, Submodule.map_comap_subtype,
        Finset.iInf_insert, inf_comm]
    have := LinearMap.finrank_range_add_finrank_ker ψ
    have := ih hs'
    rw [Finset.sum_insert ha]
    omega

theorem w952293 {K U R ι : Type} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [AddCommGroup R] [Module K R] [Fintype ι] (st : ι → ℕ)
    (f : ι → U →ₗ[K] R) (W : ι → Submodule K R) (hW : ∀ n, Module.Finite K (W n))
    (hf : ∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n)
    (hdim : ∑ n, Module.finrank K (W n) < Module.finrank K U) :
    ∃ u ≠ 0, ∀ n, f n u = 0 := by
  classical
  have h := w135401 st f W hW hf Finset.univ
    fun _ _ _ _ => Finset.mem_univ _
  obtain ⟨⟨u, hu⟩, w713276⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega :
    0 < Module.finrank K ↥(⨅ n ∈ (Finset.univ : Finset ι), LinearMap.ker     (f n)))
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_univ, forall_const] at hu
  exact ⟨u, fun h0 => w713276 (Subtype.ext h0), hu⟩

end w403962
