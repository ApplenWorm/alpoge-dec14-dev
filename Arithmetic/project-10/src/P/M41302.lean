module
public import P.M87300

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v786994
theorem w391892 {K : Type} [Field K] [CharZero K] {τ : Type} (t : Finset τ) (f : τ → Derivation ℚ K K)
    (x : K) : (∑ k ∈ t, f k) x = ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem w909421 {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K) (D : Fin s → Derivation ℚ K K)
    (dual : ∀ i j, D i (T j) = if i = j then 1 else 0) : LinearIndependent K D := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun E : Derivation ℚ K K => E (T j)) hg
  simp only [w391892, Derivation.smul_apply, dual, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Derivation.zero_apply] at h
  exact h

theorem w156643.w336344 (expansion : w306177) {𝒮 : w192698} (X : w156643 𝒮) : X.w901989 X.D := by
  refine ⟨⟨X.vertical, w909421 X.T X.D X.dual⟩, fun a b => ?_⟩
  have w637352 : w850248.w101243 X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have w225853 : ∀ x ∈ X.κ, ⁅X.D a, X.D b⁆ x = 0 := by
    intro x hx
    rw [Derivation.commutator_apply, X.vertical b x hx, X.vertical a x hx, map_zero, map_zero, sub_zero]
  rw [expansion X.K X.κ X.s X.T X.D X.basis w637352 _ w225853]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem w483963 : w625638 := by
  intro w130639 w321619 generated expansion 𝒮
  refine ⟨fun y => ?_, fun X => w156643.w336344 expansion X⟩
  obtain ⟨κ, hκ⟩ := w321619 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 𝒮.tendsto
  obtain ⟨K, w413455, w067778, ι, κ', s, T, hmem, hfg, hbasis, hrange⟩ := generated 𝒮.𝔸.L κ y
  obtain ⟨D, w363338, w637352⟩ := w130639 K κ' s T hbasis
  have w181343 : ((κ : Set 𝒮.𝔸.L) ∪ (y : Set 𝒮.𝔸.L)) = {x | 𝒮.𝔸.v665907 x} ∪ (y : Set 𝒮.𝔸.L) := by
    ext x
    simp only [Set.mem_union, SetLike.mem_coe, Set.mem_ofPred_eq, hκ]
  refine ⟨{ K := K, field := w413455, charZero := w067778, ι := ι, κ := κ'
            mem_iff := fun x => (hmem x).trans (hκ _)
            w069986 := fun z hz => ?_
            fg := hfg, s := s, T := T, basis := hbasis, D := D, vertical := w363338, dual := w637352 }, ?_⟩
  · have hz' : z ∈ ι.fieldRange := by
      rw [hrange]
      exact Subfield.subset_closure (Or.inl ((hκ z).2 hz))
    exact RingHom.mem_fieldRange.1 hz'
  · show ι.fieldRange = _
    rw [hrange, w181343]

end w439130.V.w564828.v786994
