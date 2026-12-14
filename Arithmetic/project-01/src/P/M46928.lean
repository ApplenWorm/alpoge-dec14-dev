import Mathlib

set_option autoImplicit false
noncomputable section
namespace w675311.w083158
open Set

variable {k F E L : Type} [Field k] [Field F] [Field E] [Field L] [Algebra k F] [Algebra k E] [Algebra F L]

def w620833 (A : Subalgebra k E) (D : Derivation k E E) (h : ∀ x ∈ A, D x ∈ A) : Derivation k A A where
  toFun a := ⟨D a, h _ a.2⟩
  map_add' a b := Subtype.ext (D.map_add a b)
  map_smul' c a := Subtype.ext (D.map_smul c a)
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' a b := Subtype.ext (D.leibniz a b)

theorem v959090 {S : Set L} (D : Derivation F L L) (h : ∀ s ∈ S, D s ∈ Algebra.adjoin F S) (x : L) (hx : x ∈ Algebra.adjoin F S) :
    D x ∈ Algebra.adjoin F S :=
  Algebra.adjoin_induction (p := fun x _ => D x ∈ Algebra.adjoin F S) h
    (fun c => by rw [D.map_algebraMap]; exact zero_mem _) (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b)
    (fun _ _ hx hy a b => by
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]; exact add_mem (mul_mem hx b) (mul_mem hy a)) hx

variable (j : E →+* L) (hj : ∀ c, j (algebraMap k E c) = algebraMap F L (algebraMap k F c))
include hj

theorem w995028 {ι : Type} (y : ι → E) (x : E) (hx : x ∈ Algebra.adjoin k (range y)) :
    j x ∈ Algebra.adjoin F (range fun i => j (y i)) :=
  Algebra.adjoin_induction (p := fun x _ => j x ∈ Algebra.adjoin F (range fun i => j (y i)))
    (by rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩)
    (fun c => by rw [hj]; exact Subalgebra.algebraMap_mem _ _) (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b)
    (fun _ _ _ _ a b => by rw [map_mul]; exact mul_mem a b) hx

omit hj in
theorem w348245 (A : Subalgebra k E) [IsFractionRing A E] (S : Set L) (h : ∀ x ∈ A, j x ∈ Algebra.adjoin F S)
    (top : IntermediateField.adjoin F (range j) = ⊤) : IsFractionRing (Algebra.adjoin F S) L := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  have le : IntermediateField.adjoin F (range j) ≤ IntermediateField.adjoin F S := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨e, rfl⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective A e
    rw [map_div₀]
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin F S (h _ a.2)) (IntermediateField.algebra_adjoin_le_adjoin F S (h _ b.2))
  obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.1 (le (top ▸ trivial : z ∈ _))
  exact ⟨⟨r, hr⟩, ⟨s, hs⟩, e⟩

theorem v891008 {ι : Type} [Fintype ι] (z : ι → L) (hz : ∀ i, z i ∈ Submodule.span F (range j)) :
    ∃ (q : ℕ) (c : Fin q → F) (x : Fin q → ι → E), LinearIndependent k c ∧ ∀ i, z i = ∑ l, c l • j (x l i) := by
  classical
  let bs := Module.Basis.ofVectorSpace k F
  let T : (Module.Basis.ofVectorSpaceIndex k F →₀ E) →+ L :=
    Finsupp.liftAddHom fun l => (DistribSMul.toAddMonoidHom L (bs l)).comp j.toAddMonoidHom
  have h1 : ∀ w ∈ Submodule.span F (range j), ∀ c : F, c • w ∈ T.range := fun w hw => by
    refine Submodule.span_induction (p := fun w _ => ∀ c : F, c • w ∈ T.range) ?_ (fun c => by rw [smul_zero]; exact zero_mem _)
      (fun _ _ _ _ a b c => by rw [smul_add]; exact add_mem (a c) (b c)) (fun a _ _ h c => by rw [smul_smul]; exact h _) hw
    rintro _ ⟨e, rfl⟩ c
    rw [← bs.linearCombination_repr c, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul]
    refine sum_mem fun l _ => ⟨Finsupp.single l (algebraMap k E (bs.repr c l) * e), ?_⟩
    rw [Finsupp.liftAddHom_apply_single]
    show bs l • j _ = _
    rw [map_mul, hj, ← Algebra.smul_def, smul_smul, Algebra.smul_def (bs.repr c l), mul_comm]
  have h2 : ∀ i, ∃ f, T f = z i := fun i => by have := h1 _ (hz i) 1; rwa [one_smul] at this
  choose f hf using h2
  let S := Finset.univ.biUnion fun i => (f i).support
  refine ⟨S.card, fun l => bs (S.equivFin.symm l), fun l i => f i (S.equivFin.symm l),
    bs.linearIndependent.comp _ (Subtype.val_injective.comp S.equivFin.symm.injective), fun i => ?_⟩
  rw [Equiv.sum_comp S.equivFin.symm fun s : S => bs s • j (f i s), Finset.sum_coe_sort S fun s => bs s • j (f i s), ← hf,
    Finsupp.liftAddHom_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (f i).support) (Finset.mem_univ i))
      _ fun _ _ => map_zero _]
  rfl

omit hj in
theorem w117370 (O : ValuationSubring L) {b : L} : O.valuation b = 1 ↔ b ≠ 0 ∧ b ∈ O ∧ b⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀]
  refine ⟨fun h => ⟨fun e => ?_, h.le, by rw [h, inv_one]⟩, fun ⟨h0, h1, h2⟩ => le_antisymm h1 ?_⟩
  · rw [e, map_zero] at h; exact zero_ne_one h
  · exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0))).1 h2

omit hj in
theorem w214692 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (π : (ι → κ) → L) (I : ι → κ) :
    ∑ J, π J * ∏ t, (if I t = J t then (1 : L) else 0) = π I := by
  rw [Finset.sum_eq_single I (fun J _ n => ?_) fun n => (n (Finset.mem_univ _)).elim]
  · simp
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 n
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht.symm), mul_zero]

omit hj in
theorem w184296 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {q : ℕ} (c : Fin q → F) (x : Fin q → (ι → κ) → E) (e : E)
    (v : ι → κ → E) : j e * ∑ J : ι → κ, (∑ l, c l • j (x l J)) * ∏ t, j (v t (J t)) =
      ∑ l, c l • j (e * ∑ J : ι → κ, x l J * ∏ t, v t (J t)) := by
  simp only [map_mul, map_sum, map_prod, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]
  exact Finset.sum_comm

end w675311.w083158
