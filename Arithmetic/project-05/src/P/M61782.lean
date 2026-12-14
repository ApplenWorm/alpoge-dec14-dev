module
public import P.M27902
public import P.M66441
public import P.M58619
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

noncomputable section
namespace w387988.w430892.w577383
open MvPolynomial

theorem w232875 {F ι κ : Type} [Field F] [CharZero F] [Fintype ι] [Fintype κ]
    (f : κ → MvPolynomial ι F) {m : ℕ} (hm : 1 ≤ m) (hf : ∀ k, (f k).IsHomogeneous m)
    (h0 : ∀ x : ι → AlgebraicClosure F, (∀ k, aeval x (f k) = 0) → x = 0) (b : ι) :
    ∃ N, 1 ≤ N ∧ N ≤ (Fintype.card ι * m + 1) ^ Fintype.card ι ∧ X b ^ N ∈ Ideal.span (Set.range f) := by
  classical
  have w062432 : ∀ i, X i ∈ (Ideal.span (Set.range f)).radical := by
    intro i
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure F), mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := h0 x fun k => (mem_zeroLocus_iff.1 hx) _ (Ideal.subset_span ⟨k, rfl⟩)
    simp [hx0]
  choose N hN using w062432
  have w462571 : ∀ i, X i ^ (∑ j, N j) ∈ Ideal.span (Set.range f) := by
    intro i
    rw [← Nat.sub_add_cancel (Finset.single_le_sum (fun j _ => Nat.zero_le (N j))
      (Finset.mem_univ i)), pow_add]
    exact Ideal.mul_mem_left _ _ (hN i)
  have hint := w439130.V.w618655.w798481.w682428.w420376 f hm hf w462571
  haveI : Infinite F := Infinite.of_injective _ (Nat.cast_injective (R := F))
  obtain ⟨y, hy, hind, w110784⟩ := w293326 f hm hf hint
  obtain ⟨N', h1, hN', hmem⟩ := w697977 y hm (fun l => (hy l).1) hind b (w110784 b)
  refine ⟨N', h1, hN', ?_⟩
  refine Ideal.span_le.2 ?_ hmem
  rintro _ ⟨l, rfl⟩
  exact (Submodule.span_le (p := (Ideal.span (Set.range f)).restrictScalars F)).2
    (fun z hz => Ideal.subset_span hz) (hy l).2

end w387988.w430892.w577383
