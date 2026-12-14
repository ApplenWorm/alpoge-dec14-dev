module
public import P.M53833
public import P.M04009

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal
open NumberField w681870 IntermediateField
open scoped TensorProduct

private theorem v883496 {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F]
    [Algebra w687479 F] {a : L →+* w687479} {ψ : K →+* F} (h : w475692 a ψ) (φ : K →ₐ[L] K) :
    ∃ ν : F →ₐ[w687479] F, ∀ y, ν (ψ y) = ψ (φ y) := by
  let _ := a.toAlgebra
  let _ := (ψ.comp (algebraMap L K)).toAlgebra
  have : IsScalarTower L w687479 F := .of_algebraMap_eq fun y => RingHom.congr_fun h.1 y
  have := w897831.w224607 a
  let ψ' : K →ₐ[L] F := ⟨ψ, fun _ => rfl⟩
  let μ : ∀ _ : K →ₐ[L] F, w687479 ⊗[L] K →ₐ[w687479] F := fun k => Algebra.TensorProduct.lift (Algebra.ofId _ _) k
    fun _ _ => .all _ _
  have inj : Function.Injective (μ ψ') := by
    let b := Module.Basis.ofVectorSpace L K
    have li := h.2.1
    rw [show (algebraMap L K).toAlgebra = ‹Algebra L K› from Algebra.algebra_ext _ _ fun _ => rfl,
      show (algebraMap w687479 F).toAlgebra = ‹Algebra w687479 F› from Algebra.algebra_ext _ _ fun _ => rfl] at li
    refine (μ ψ').toLinearMap.injective_of_linearIndependent (Algebra.TensorProduct.basis w687479 b).span_eq ?_
    rw [show (μ ψ').toLinearMap ∘ Algebra.TensorProduct.basis w687479 b = ψ ∘ b from funext fun i => by simp [μ, ψ'],
      linearIndependent_iff_finset_linearIndependent]
    exact fun t => (linearIndependent_equiv t.equivFin.symm).1
      (li _ _ (b.linearIndependent.comp _ (Subtype.val_injective.comp t.equivFin.symm.injective)))
  have : IsDomain (w687479 ⊗[L] K) := inj.isDomain (μ ψ').toRingHom
  have w397363 : IsField (w687479 ⊗[L] K) := Algebra.TensorProduct.isField_of_isAlgebraic L w687479 K (.inl inferInstance)
  have w069986 : Function.Surjective (μ ψ') := fun y => by
    let _ := w397363.toField
    refine (Subfield.closure_le (t := (μ ψ').toRingHom.fieldRange)).2 ?_ (h.2.2 ▸ Subfield.mem_top y)
    rintro _ (⟨c, rfl⟩ | ⟨x, rfl⟩)
    exacts [⟨_, (μ ψ').commutes c⟩, ⟨1 ⊗ₜ x, by simp [μ, ψ']⟩]
  refine ⟨(μ (ψ'.comp φ)).comp (AlgEquiv.ofBijective _ ⟨inj, w069986⟩).symm, fun y => ?_⟩
  have e : (AlgEquiv.ofBijective _ ⟨inj, w069986⟩).symm (ψ y) = 1 ⊗ₜ y :=
    (AlgEquiv.symm_apply_eq _).2 (show ψ y = μ ψ' (1 ⊗ₜ y) by simp [μ, ψ'])
  exact (congrArg (μ (ψ'.comp φ)) e).trans (by simp [μ, ψ'])

public theorem w801499 : w993990 := by
  intro K₀ hA hF L K F _ _ _ _ _ _ a ψ hψ g s w O T φ hs hT hb fix
  obtain ⟨ν, hν⟩ := v883496 hψ φ
  obtain ⟨v, w573381, fr, cut⟩ := K₀.w190199 L K F a ψ hψ g s w O T hs hT hb
  have w583038 : ∀ (n : ℕ) x, x ∈ O ↔ w578634 v (ν ^ n) (ψ x) ≤ 1 := fun n => by
    induction n with
    | zero => exact cut
    | succ n ih => exact fun x => by rw [← fix, ih, ← hν, pow_succ]; rfl
  have pl := fun n : ℕ => hA L K F a ψ hψ g s w O T (w578634 v (ν ^ n)) hs hT hb
    (fun c => (congrArg v ((ν ^ n).commutes c)).trans (w573381.const c)) (w583038 n)
  have := fr.basis.2
  obtain ⟨i, j, lt, e⟩ := (hF (adjoin w687479 (Set.range (ψ ∘ T))) F 
    (v.comap (algebraMap (adjoin w687479 (Set.range (ψ ∘ T))) F))).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => w578634 v (ν ^ n)) fun n => by
      refine Valuation.ext (R := adjoin w687479 (Set.range (ψ ∘ T))) fun ⟨x, hx⟩ => ?_
      obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff _ _ _).1 hx
      change w578634 v (ν ^ n) (_ / _) = v (_ / _)
      rw [map_div₀, map_div₀, K₀.w331257 F s _ g _ (pl n).1 (pl n).2 P, K₀.w331257 F s _ g _ (pl n).1 (pl n).2 Q,
        K₀.w331257 F s _ g _ w573381 fr P, K₀.w331257 F s _ g _ w573381 fr Q]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
  exact ⟨ν, _, m + 1, hν, m.succ_pos, .trans (by rw [add_assoc, pow_add ν i]; rfl) e.symm, (pl i).1, (pl i).2, w583038 i⟩

end w439130.w611278.w561494
