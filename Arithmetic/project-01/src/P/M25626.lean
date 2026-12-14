import P.M09355
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555
open MvPolynomial IntermediateField E291425
open w955610 (v343061)
variable {κ : Type} [Field κ]

variable {Ω : Type} [Field Ω] [Algebra κ Ω]
theorem w479827 {O R : IntermediateField κ Ω} (lt : O < R) (w884758 : ∀ a ∈ R, IsAlgebraic O a → a ∈ O)
    (w456816 : ∀ a : Fin 3 → Ω, (∀ i, a i ∈ R) → ¬ AlgebraicIndependent κ a) {u w : Ω} (hu : u ∈ O) (hw : w ∈ O)
    (w753228 : Transcendental κ u) : IsAlgebraic κ⟮u⟯ w := by
  by_contra t1
  refine lt.not_ge fun a ha => w884758 a ha (by_contra fun t2 => ?_)
  have w674330 : AlgebraicIndependent κ fun o : Option Unit => o.elim w fun _ => u :=
    AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_unique_type_iff.2 w753228,
      fun h => t1 (IntermediateField.isAlgebraic_adjoin_iff.2 (by rwa [Set.range_const] at h))⟩
  have le : Algebra.adjoin κ (Set.range fun o : Option Unit => o.elim w fun _ => u) ≤ O.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨_ | _, rfl⟩; exacts [hw, hu])
  have w399631 := (AlgebraicIndependent.option_iff (a := a)).2 ⟨w674330, fun h => t2 (h.tower_top_of_subalgebra_le le)⟩
  refine w456816 _ (fun i => ?_) (w399631.comp ![none, some none, some (some ())] (by decide))
  fin_cases i
  exacts [ha, lt.le hw, lt.le hu]
theorem w587731 {L : Type} [Field L] [Algebra κ L] (g : L →ₐ[κ] Ω) {u w : L} (h : IsAlgebraic κ⟮u⟯ w) : IsAlgebraic κ⟮g u⟯ (g w) := by
  have le : κ⟮u⟯ ≤ κ⟮g u⟯.comap g := adjoin_simple_le_iff.2 (mem_adjoin_simple_self κ (g u))
  exact h.ringHom_of_comp_eq ((g.toRingHom.comp (algebraMap κ⟮u⟯ L)).codRestrict κ⟮g u⟯ fun b => le b.2) g.toRingHom
    (RingHom.injective _) (RingHom.ext fun _ => rfl)

end w901613.w546555
