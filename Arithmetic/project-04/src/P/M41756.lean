import Mathlib
set_option autoImplicit false

noncomputable section
namespace w258468.w824401
open IntermediateField (adjoin adjoin_le_iff subset_adjoin)
open Set (range range_subset_iff)
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [Algebra F L]

theorem w057683 {A B : IntermediateField F L} (h : A ≤ B) (a : Algebra.IsAlgebraic A L) : Algebra.IsAlgebraic B L :=
  ⟨fun x => IsAlgebraic.tower_top_of_subalgebra_le (A := A.toSubalgebra) (B := B.toSubalgebra) h (a.1 x)⟩

variable [Algebra k F] [Algebra k L] [IsScalarTower k F L]
theorem w069075 (j : K →ₐ[k] L) (a : Algebra.IsAlgebraic (adjoin F (range j)) L) : Algebra.trdeg F L ≤ Algebra.trdeg k K := by
  obtain ⟨τ, y, hy⟩ := exists_isTranscendenceBasis' k K
  obtain ⟨B, hB⟩ : ∃ B, B = adjoin F (range (j ∘ y)) := ⟨_, rfl⟩
  have le : adjoin k (range y) ≤ (B.restrictScalars k).comap j :=
    adjoin_le_iff.2 (range_subset_iff.2 fun i => hB.ge (subset_adjoin F _ (Set.mem_range_self i)))
  have al : ∀ x, IsAlgebraic B (j x) := fun x => (hy.isAlgebraic_field.1 x).ringHom_of_comp_eq
    ((j.toRingHom.comp (algebraMap (adjoin k (range y)) K)).codRestrict B fun a => le a.2) j.toRingHom (RingHom.injective _) rfl
  have a1 : Algebra.IsAlgebraic (algebraicClosure B L) L := w057683 (B := (algebraicClosure B L).restrictScalars F)
    (adjoin_le_iff.2 (range_subset_iff.2 fun x => mem_algebraicClosure_iff.2 (al x))) a
  have a2 : Algebra.IsAlgebraic B L := Algebra.IsAlgebraic.trans B (algebraicClosure B L) L
  subst hB
  have := IntermediateField.isAlgebraic_adjoin_iff_top.1 a2
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk F (range (j ∘ y))).trans (Cardinal.mk_range_le.trans_eq hy.cardinalMk_eq_trdeg)

theorem w877883 (j : K →ₐ[k] L) (E : IntermediateField k K) (a : Algebra.IsAlgebraic (adjoin F (range (j.comp E.val))) L) {n : ℕ}
    (t : Algebra.trdeg k K = n) (t' : Algebra.trdeg F L = Algebra.trdeg k K) : Algebra.IsAlgebraic E K := by
  have le := t'.ge.trans (w069075 _ a)
  have s := (trdeg_add_eq k E (A := K)).trans t
  have fin : (n : Cardinal) < Cardinal.aleph0 := Cardinal.lt_aleph0.2 ⟨n, rfl⟩
  obtain ⟨p, hp⟩ := Cardinal.lt_aleph0.1 ((le_self_add.trans_eq s).trans_lt fin)
  obtain ⟨q, hq⟩ := Cardinal.lt_aleph0.1 ((le_add_self.trans_eq s).trans_lt fin)
  rw [hp, hq] at s
  rw [t, hp] at le
  norm_cast at s le
  refine trdeg_eq_zero_iff.1 (hq.trans ?_)
  rw [show q = 0 by omega, Nat.cast_zero]
end w258468.w824401
