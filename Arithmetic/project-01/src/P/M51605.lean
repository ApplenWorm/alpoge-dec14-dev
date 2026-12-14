import Mathlib

set_option autoImplicit false

namespace w675311.E.w685821
theorem w581994 {k ι α : Type} [Field k] [Fintype ι] [DecidableEq ι] (w : α → ι → k) (h : ∀ y : ι → k, (∀ a, ∑ r, w a r * y r = 0) → y = 0) :
    ∃ I : ι → α, (Matrix.of fun q r => w (I q) r).det ≠ 0 := by
  have t : ⊤ ≤ Submodule.span k (Set.range w) := by
    by_contra hn
    obtain ⟨f, w085608, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 fun e => hn e.ge)
    have := h (fun r => f fun j => if r = j then 1 else 0) fun a => (LinearMap.pi_apply_eq_sum_univ f (w a)).symm.trans (hf (Submodule.subset_span ⟨a, rfl⟩))
    refine w085608 (LinearMap.ext fun x => (LinearMap.pi_apply_eq_sum_univ f x).trans (Finset.sum_eq_zero fun r _ => ?_))
    rw [congrFun this r, Pi.zero_apply, smul_zero]
  obtain ⟨κ, a, -, sp, li⟩ := exists_linearIndependent' k w
  let e := (Pi.basisFun k ι).indexEquiv (Module.Basis.mk li (t.trans sp.ge))
  exact ⟨a ∘ e, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (li.comp e e.injective))).ne_zero⟩
end w675311.E.w685821
