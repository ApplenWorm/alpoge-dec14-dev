import Mathlib
set_option autoImplicit false

namespace w258468.w042239
open IntermediateField Set
variable {k L W : Type} [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W] {N : ℕ} {ξ : Fin N → L}
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w397048 (h : adjoin k (range ξ) = ⊤) : Algebra.trdeg k L ≤ N := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range ξ)) L :=
    isAlgebraic_adjoin_iff_top.1 ⟨fun x => isAlgebraic_algebraMap (⟨x, h.ge mem_top⟩ : adjoin k (range ξ))⟩
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (range ξ)).trans (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fin N))
theorem w175838 (j : W →ₐ[k] L) (h : ∀ w, j w ∈ adjoin k (range ξ)) : Algebra.trdeg k W ≤ N :=
  (trdeg_le_of_injective (j.codRestrict (adjoin k (range ξ)).toSubalgebra h) fun _ _ e => j.injective (congrArg Subtype.val e)).trans
    (w397048 (L := adjoin k (range ξ)) (ξ := fun i => ⟨ξ i, subset_adjoin _ _ ⟨i, rfl⟩⟩) (lift_injective _ (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)))
theorem w468006 (P : MvPolynomial (Fin N) k) : MvPolynomial.aeval ξ P ∈ adjoin k (range ξ) :=
  algebra_adjoin_le_adjoin k _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
theorem rep {σ s : ℕ} (n : adjoin k (range ξ) ≠ ⊥) (a : N ≤ σ) (b : σ ≤ s) : ∃ π : Fin s → Fin σ, Function.Surjective π := by
  have p : 0 < σ := Nat.pos_of_ne_zero fun z => n (by
    obtain rfl : N = 0 := by omega
    rw [range_eq_empty, adjoin_empty])
  exact ⟨fun i => ⟨i % σ, Nat.mod_lt _ p⟩, fun i => ⟨i.castLE b, Fin.ext (Nat.mod_eq_of_lt i.2)⟩⟩
theorem w074208 {α : Type} {B : ℕ} (h : α → ENat.card α ≤ B) : ENat.card α ≤ B := by
  rcases isEmpty_or_nonempty α with e | ⟨⟨a⟩⟩
  · simp [ENat.card]
  · exact h a
theorem v452230 {m : ℕ → ℕ} (c : Computable m) : Computable fun n => n + m n := Computable₂.comp Primrec.nat_add.to_comp Computable.id c
theorem v799816 {m : ℕ → ℕ} (c : Computable m) : Computable fun n => (n + 2) * (m n + 1) ^ 2 :=
  (Computable₂.comp Primrec.nat_mul.to_comp (Computable.succ.comp Computable.succ) (Computable₂.comp Primrec.nat_mul.to_comp (Computable.succ.comp c) (Computable.succ.comp c))).of_eq fun n => by rw [sq]
end w258468.w042239
