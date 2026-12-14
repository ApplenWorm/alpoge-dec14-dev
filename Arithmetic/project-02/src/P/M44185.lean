import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w408974 : w372553 := by
  intro cl hK k F _ _ _ _ X A B M w091560 hbase w795580 f hf
  have hinf : Infinite k := by
    have := (‹w030724 k F›).w734117
    exact Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have : Infinite (w877358 k F) := cl.w807625 k F
  obtain ⟨P0⟩ : Nonempty (w877358 k F) := inferInstance
  obtain ⟨s, w630804, hs0, -⟩ := hbase P0
  have hsA := w091560 w630804
  have w793715 : {P : w877358 k F | P.v121985 s + A P ≠ 0}.Finite := by
    refine ((cl.w907986 k F s hs0).union A.support.finite_toSet).subset fun P hP => ?_
    simp only [Set.mem_setOf_eq] at hP
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
      not_not] at h
    obtain ⟨h1, h2⟩ := h
    exact hP (by omega)
  let p : Option (w877358 k F) → Submodule k M := fun i =>
    i.elim ⊥ fun P => (w169090 k (A - Finsupp.single P 1)).comap M.subtype
  have hp : ∀ i, p i ≠ ⊤ := by
    rintro (_ | P)
    · intro h
      have hmem : (⟨s, w630804⟩ : M) ∈ p none := by
        rw [h]
        exact Submodule.mem_top
      change (⟨s, w630804⟩ : M) ∈ (⊥ : Submodule k M) at hmem
      rw [Submodule.mem_bot] at hmem
      exact hs0 (congrArg Subtype.val hmem)
    · intro h
      obtain ⟨s', w655844, w782775, w607090⟩ := hbase P
      have hmem : (⟨s', w655844⟩ : M) ∈ p (some P) := by
        rw [h]
        exact Submodule.mem_top
      change s' ∈ w169090 k (A - Finsupp.single P 1) at hmem
      rw [cl.w335429] at hmem
      have h1 := (P.w428718 w782775).1 (hmem P)
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h1
      omega
  have hcard : (((insert none (w793715.toFinset.map Function.Embedding.some)).card : ℕ) : ℕ∞) < ENat.card k := by
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.coe_lt_top _
  obtain ⟨t, -, ht⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt _ p hp hcard)
  have ht' : ∀ i ∈ insert none (w793715.toFinset.map Function.Embedding.some), t ∉ p i :=
    fun i hi hti => ht (Set.mem_iUnion₂.2 ⟨i, hi, hti⟩)
  have w846707 : (t : F) ≠ 0 := by
    intro h0
    apply ht' none (Finset.mem_insert_self _ _)
    change t ∈ (⊥ : Submodule k M)
    rw [Submodule.mem_bot]
    exact Subtype.ext h0
  have htA := w091560 t.2
  have w083895 : ∀ P : w877358 k F, P.v121985 s + A P = 0 ∨ P.v121985 (t : F) + A P = 0 := by
    intro P
    by_cases hP : P.v121985 s + A P = 0
    · exact Or.inl hP
    right
    have w144009 : P ∈ w793715.toFinset := w793715.mem_toFinset.2 hP
    have hn : (t : F) ∉ w169090 k (A - Finsupp.single P 1) := fun hmem => ht' (some P)
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ w144009)) hmem
    rw [cl.w335429] at hn
    obtain ⟨Q, hQ⟩ := not_forall.1 hn
    have w348573 := htA
    rw [cl.w335429] at w348573
    have hQP : Q = P := by
      by_contra w713276
      apply hQ
      simpa [Finsupp.single_apply, Ne.symm w713276] using w348573 Q
    subst hQP
    have h1 := (Q.w428718 w846707).1 (w348573 Q)
    have h2 : ¬ (-((A - Finsupp.single Q 1 : v211053 k F) Q) ≤ Q.v121985 (t : F)) := fun h => hQ (Or.inr h)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
    omega
  obtain ⟨u, hu, v, w573381, rfl⟩ := cl.w954981 k F A B s t hsA htA hs0 w846707 w083895 w795580 f hf
  exact Submodule.add_mem _ (Submodule.mul_mem_mul w630804 hu) (Submodule.mul_mem_mul t.2 w573381)

end w439130.w902588.v878938
