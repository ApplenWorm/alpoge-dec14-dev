import Mathlib

set_option autoImplicit false
namespace w258468.w332925.W
open Set
variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K]
theorem v072991 {z : σ → K} (tb : IsTranscendenceBasis k z) {x : ι → K} (top : IntermediateField.adjoin k (range x) = ⊤) : ∃ J : σ → ι, IsTranscendenceBasis k (x ∘ J) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range x)) K := IntermediateField.isAlgebraic_adjoin_iff_top.1
    ⟨fun a => isAlgebraic_algebraMap (⟨a, top.ge trivial⟩ : IntermediateField.adjoin k (range x))⟩
  obtain ⟨t, l, h⟩ := exists_isTranscendenceBasis_subset (R := k) (range x)
  obtain ⟨e⟩ := Cardinal.eq.1 (tb.cardinalMk_eq h)
  choose J w513829 using fun i => l (e i).2
  exact ⟨J, (funext w513829 : x ∘ J = Subtype.val ∘ e) ▸ (isTranscendenceBasis_equiv e).2 h⟩
theorem w667821 [Fintype ι] (w : ι → K) (O : ValuationSubring K) : ∃ b : Finset ι, ∏ i ∈ b, w i ≠ 0 ∧ (∀ I : Finset ι, (∏ i ∈ I, w i) / ∏ i ∈ b, w i ∈ O) ∧
    ∀ a ∈ range w, a ∈ O → ∃ I : Finset ι, (∏ i ∈ I, w i) / ∏ i ∈ b, w i = a := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : Finset ι, ∀ i, i ∈ b ↔ w i ∉ O := ⟨Finset.univ.filter (w · ∉ O), by simp⟩
  have n : ∀ I ⊆ b, ∏ i ∈ I, w i ≠ 0 := fun I l => Finset.prod_ne_zero_iff.2 fun i m z => (hb i).1 (l m) (z ▸ O.zero_mem)
  refine ⟨b, n b subset_rfl, fun I => ?_, ?_⟩
  · rw [← Finset.prod_inter_mul_prod_sdiff I b, ← Finset.prod_inter_mul_prod_sdiff b I, Finset.inter_comm b, mul_div_mul_left _ _ (n _ Finset.inter_subset_right),
      div_eq_mul_inv, ← Finset.prod_inv_distrib]
    exact mul_mem (prod_mem fun i m => not_not.1 (mt (hb i).2 (Finset.mem_sdiff.1 m).2)) (prod_mem fun i m => (O.mem_or_inv_mem _).resolve_left ((hb i).1 (Finset.mem_sdiff.1 m).1))
  · rintro _ ⟨i, rfl⟩ m
    exact ⟨insert i b, by rw [Finset.prod_insert fun q => (hb i).1 q m, mul_div_cancel_right₀ _ (n b subset_rfl)]⟩
theorem v452872 {n : ℕ} [Fintype ι] (ξ : ι → K) : ∃ (μ : Type) (_ : Fintype μ) (w : μ → K), Fintype.card μ = Fintype.card ι + Fintype.card ι * (Fintype.card ι * ((n + 1) * (n + 1))) ∧
    range ξ ⊆ range w ∧ (∀ a b, ∀ p ≤ n, ∀ q ≤ n, ξ a ^ p / ξ b ^ q ∈ range w) ∧ ∀ i, (∃ a, w i = ξ a) ∨ ∃ a b, ∃ p ≤ n, ∃ q ≤ n, w i = ξ a ^ p / ξ b ^ q :=
  ⟨ι ⊕ ι × ι × Fin (n + 1) × Fin (n + 1), inferInstance, Sum.elim ξ fun z => ξ z.1 ^ z.2.2.1.1 / ξ z.2.1 ^ z.2.2.2.1, by simp, range_subset_iff.2 fun a => ⟨.inl a, rfl⟩,
    fun a b p l q l' => ⟨.inr (a, b, ⟨p, Nat.lt_succ_of_le l⟩, ⟨q, Nat.lt_succ_of_le l'⟩), rfl⟩,
    fun i => i.rec (fun a => .inl ⟨a, rfl⟩) fun z => .inr ⟨_, _, _, z.2.2.1.is_le, _, z.2.2.2.is_le, rfl⟩⟩
theorem v347419 [Fintype ι] (w : ι → K) : ∃ x : Fin (2 ^ Fintype.card ι) → K, (range x = range fun I : Finset ι => ∏ i ∈ I, w i) ∧ range w ⊆ range x ∧ ∀ O : ValuationSubring K,
    ∃ b, x b ≠ 0 ∧ (∀ l, x l / x b ∈ O) ∧ ∀ a ∈ range w, a ∈ O → ∃ l, x l / x b = a := by
  obtain ⟨e⟩ : Nonempty (Fin (2 ^ Fintype.card ι) ≃ Finset ι) := ⟨(Fintype.equivFinOfCardEq Fintype.card_finset).symm⟩
  refine ⟨fun l => ∏ i ∈ e l, w i, e.surjective.range_comp fun I : Finset ι => ∏ i ∈ I, w i, range_subset_iff.2 fun i => ⟨e.symm {i}, by simp⟩, fun O => ?_⟩
  obtain ⟨b, h1, h2, h3⟩ := w667821 w O
  obtain ⟨b, rfl⟩ := e.surjective b
  exact ⟨b, h1, fun l => h2 _, fun a m o => e.surjective.exists.1 (h3 a m o)⟩
end w258468.w332925.W
