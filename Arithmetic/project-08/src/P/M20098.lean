import P.M75986
import P.M26786
import P.M38758

noncomputable section

open Module Filter IntermediateField

namespace w439130.w705092.Field.w084354

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w945804 [PerfectField k] (c : v251379) {φ : K} (hφ : Transcendental k φ)
    [FiniteDimensional k⟮φ⟯ K] : ∃ s : ℕ, ∀ m, FiniteDimensional k (w146028 k φ m) ∧
      finrank k (w146028 k φ m) ≤ (m + s) * finrank k⟮φ⟯ K := by
  have e : k⟮φ⁻¹⟯ = k⟮φ⟯ := le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k φ)))
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k φ⁻¹)))
  have h0 : φ ≠ 0 := fun h => hφ (h ▸ isAlgebraic_zero)
  have : FiniteDimensional k⟮φ⁻¹⟯ K := by rwa [e]
  have : Algebra.IsIntegral k (Algebra.adjoin k {(0 : K)}) := .adjoin fun x hx => hx ▸ isIntegral_zero
  have alg {f : K} (h : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → f ∈ P) : IsAlgebraic k f :=
    (isIntegral_trans f ((w856997 0 f).2 fun P hP _ => h P hP) : IsIntegral k f).isAlgebraic
  refine ⟨1, fun m => ?_⟩
  obtain ⟨W, _, hW, h⟩ := w692841 (t := φ⁻¹) (fun h => hφ (IsAlgebraic.inv_iff.1 h)) (m + 1)
  have hL := (c k K φ hφ ‹_›).2.2.2.1 m
  let R := (integralClosure (Algebra.adjoin k {φ⁻¹}) K).toSubmodule.restrictScalars k
  let T : w146028 k φ m →ₗ[k] W.map R.mkQ :=
    (R.mkQ ∘ₗ LinearMap.mulRight k φ ∘ₗ (w146028 k φ m).subtype).codRestrict _ fun f => by
      obtain ⟨w, hw, hi⟩ := h (f.1 * φ) (by convert ((hL _).1 f.2).2 using 1; rw [inv_pow, pow_succ]; field_simp)
      exact ⟨w, hw, ((Submodule.Quotient.eq _).2 hi).symm⟩
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun f hf => by
    have h1 := (w856997 _ _).1 ((hL _).1 f.2).1
    have h2 := (w856997 φ⁻¹ (f.1 * φ)).1 ((Submodule.Quotient.mk_eq_zero R).1 (congrArg Subtype.val hf))
    refine Subtype.ext (by_contra fun hn => hφ ?_)
    rw [← inv_mul_cancel_left₀ hn φ]
    exact (alg fun P hP => (P.mem_or_inv_mem φ).elim (h1 P hP) fun hi => by
      simpa [h0] using mul_mem (h2 P hP hi) hi).inv.mul
        (alg fun P hP => (P.mem_or_inv_mem φ).elim (fun hi => mul_mem (h1 P hP hi) hi) (h2 P hP))
  exact ⟨.of_injective T hT, (T.finrank_le_finrank_of_injective hT).trans
    ((Submodule.finrank_map_le _ _).trans (by rwa [e] at hW))⟩

end w439130.w705092.Field.w084354
