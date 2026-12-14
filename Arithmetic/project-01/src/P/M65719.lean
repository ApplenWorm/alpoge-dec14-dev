import P.M55354
import P.M87655
set_option autoImplicit false

namespace w258468.w137454
open Set

theorem w599338 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (w107538 : w803620.w951829) : w258468.w211356 := by
  intro k K _ _ _ _ fg σ _ _ _ _ _ ι _ ξ top J Δ O u i w036286 tb mem v1 w553883 hu
  obtain ⟨D, w900527, -⟩ := (w676138 k K fg σ _ tb).1
  obtain ⟨⟨w269440, w628036⟩, -, -, w215508, -⟩ := w102785 k K fg σ O u i w553883
  obtain ⟨π, un, fac⟩ := w317477 O
  have d' := w215508 π un
  obtain ⟨E, w864189, -⟩ := (w676138 k K fg σ _ d'.1).1
  have w374330 : ∀ δ : Derivation k K K, δ π ∈ O → (∀ j ≠ i, δ (u j) ∈ O) → ∀ a ∈ O, δ a ∈ O := fun δ h h' a m => by
    refine w107538 k K fg σ O _ i (δ.restrictScalars ℤ) d' (by rwa [Function.update_self]) ?_ a trivial m
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) -
    · show δ _ ∈ O
      rw [δ.map_algebraMap]
      exact zero_mem O
    · show δ _ ∈ O
      rcases eq_or_ne j i with rfl | n
      · rwa [Function.update_self]
      · rw [Function.update_of_ne n]
        exact h' j n
  have w926895 : E i π = 1 := by simpa using w864189.dual i i
  have w465394 : ∀ j ≠ i, E i (u j) = 0 := fun j n => by simpa [n, n.symm] using w864189.dual i j
  have w925767 : ∀ a ∈ Algebra.adjoin k (range ξ), a ∈ O := fun a m => by
    induction m using Algebra.adjoin_induction with
    | mem x m => exact m.elim fun l e => e ▸ mem l
    | algebraMap c => exact w628036 c
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b
  refine ⟨fun a => mem _, D, w900527, fun a x _ m => ?_⟩
  have st : ∀ y ∈ Algebra.adjoin k (range ξ), (Δ • D a) y ∈ Algebra.adjoin k (range ξ) := w006465 (D a) w036286.1 (by
    rintro _ ⟨b, rfl⟩
    have := w900527.dual a b
    rcases eq_or_ne a b with rfl | n
    · rw [show D a (ξ (J a)) = 1 by simpa using this]
      exact one_mem _
    · rw [show D a (ξ (J b)) = 0 by simpa [n, n.symm] using this]
      exact zero_mem _) w036286.2
  have w592866 : ∀ j ≠ i, (Δ • D a) (u j) ∈ O := fun j n => w925767 _ (st _ (Algebra.subset_adjoin (hu j n)))
  have q := w374330 _ (v537254 un.1 un.2.1 fac w925767 (IntermediateField.mem_adjoin_iff_div.1 (top.ge (show π ∈ (⊤ : IntermediateField k K) from trivial))) (Δ • D a) st
    fun y my => ⟨E i y, w374330 _ (w926895 ▸ one_mem O) (fun j n => w465394 j n ▸ zero_mem O) y my, w374330 (Δ • D a - (Δ • D a) π • E i) (by
      show (Δ • D a) π - (Δ • D a) π * E i π ∈ O
      rw [w926895, mul_one, sub_self]
      exact zero_mem O) (fun j n => by
      show (Δ • D a) (u j) - (Δ • D a) π * E i (u j) ∈ O
      rw [w465394 j n, mul_zero, sub_zero]
      exact w592866 j n) y my⟩) w592866 x m
  rwa [← O.valuation_le_one_iff, Derivation.smul_apply, smul_eq_mul, map_mul, v1, one_mul, O.valuation_le_one_iff] at q

end w258468.w137454
