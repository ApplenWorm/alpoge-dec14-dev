import P.M61470
import P.M08380

set_option autoImplicit false
noncomputable section
namespace w258468.w064409.C
open Set MvPowerSeries w803620
theorem w646030 (w786356 : w803620.w785269) : w258468.C.w554994 := by
  intro k K _ _ _ _ fg σ _ _ f D w357546 N V θ w010263 h
  obtain ⟨⟨τ, ty⟩, e⟩ := w786356.1 k K fg σ f D w357546
  generalize hU : Submodule.span k (insert 1 (range f)) = U at h
  have x : ∀ i, (X i : MvPowerSeries σ K) ∈ w380327 τ (U : Set K) := fun i => by
    have := w852492.w516983 (τ := τ) (S := (U : Set K)) (u := ![1, f i]) (Fin.forall_fin_two.2 ⟨hU.le (Submodule.subset_span (.inl rfl)), hU.le (Submodule.subset_span (.inr ⟨i, rfl⟩))⟩) ![f i, -1]
    simpa [v762676, e τ ty] using this
  have p : ∀ s : Finset σ, (∏ i ∈ s, X i : MvPowerSeries σ K) ∈ w380327 τ ((U ^ s.card :) : Set K) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact w852492.w637111 (w852492.w751369 U.zero_mem) 0
    | insert i s n ih =>
      rw [Finset.prod_insert n, Finset.card_insert_of_notMem n, _root_.pow_succ, _root_.mul_comm (X i)]
      exact w852492.w370546 ih (x i)
  have q := w852492.w637111 (p Finset.univ) N
  rw [← _root_.pow_mul, ← Finset.prod_pow] at q
  simp only [X_pow_eq, prod_monomial, Finset.prod_const_one] at q
  obtain ⟨n, u, c, m, q⟩ := q
  have r : v762676 τ (fun j => θ * u j) c = C θ * monomial (∑ i, Finsupp.single i N) 1 := by
    rw [q]
    simp only [v762676, _root_.map_mul, Finset.mul_sum, _root_.mul_assoc]
  refine ⟨σ, inferInstance, inferInstance, f, D, τ, fun _ => 1, ∑ i, Finsupp.single i N, ty, fun i => ⟨one_pos, by simp [Finsupp.single_apply]⟩, v762676 τ (fun j => θ * u j) c, w852492.w516983 (fun j => h _ (m ⟨j, rfl⟩)) c, ?_, fun γ n z => (z ?_).elim⟩
  · rwa [r, coeff_C_mul, coeff_monomial_same, _root_.mul_one]
  · rw [r, coeff_C_mul, coeff_monomial_ne n, mul_zero]
end w258468.w064409.C
