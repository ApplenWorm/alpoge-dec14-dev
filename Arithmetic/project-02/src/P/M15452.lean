import P.M83051

namespace w439130.w902588

open scoped Classical

namespace w485864

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem w341737 {x : F} :
    IntermediateField.adjoin k {x⁻¹} = IntermediateField.adjoin k {x} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)

private theorem w381588 (w512847 : w660009) [w030724 k F] {x : F} (hx : x ≠ 0) :
    (Function.support fun P : w877358 k F => max 0 (-P.v121985 x)).Finite :=
  (w512847 k F x hx).subset fun P hP => by
    simp only [Function.mem_support] at hP
    simp only [Set.mem_ofPred_eq]
    omega

private theorem w799700 (w512847 : w660009) [w030724 k F] {x : F} (hx : x ≠ 0) :
    (v964276 k x).w438562 = ∑ P ∈ (w512847 k F x hx).toFinset, max 0 (-P.v121985 x) := by
  unfold v211053.w438562
  rw [Finsupp.sum_of_support_subset _ (s := (w512847 k F x hx).toFinset)]
  · exact Finset.sum_congr rfl fun P _ => by rw [v432712 w512847 hx]
  · intro P hP
    rw [Finsupp.mem_support_iff, v432712 w512847 hx] at hP
    simpa using hP
  · intro _ _
    simp

private theorem w010683 (w512847 : w660009) [w030724 k F] {x : F} (hx : x ≠ 0) :
    (w838224 k x).v957260 = ∑ P ∈ (w512847 k F x hx).toFinset, max 0 (-P.v121985 x) := by
  have hsupp := w381588 (k := k) w512847 hx
  unfold v211053.v957260
  rw [Finsupp.sum_of_support_subset _ (s := (w512847 k F x hx).toFinset)]
  · unfold w838224
    exact Finset.sum_congr rfl fun P _ => by rw [v211053.w436091 _ hsupp]
  · intro P hP
    unfold w838224 at hP
    rw [Finsupp.mem_support_iff, v211053.w436091 _ hsupp] at hP
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    omega
  · intro _ _
    rfl

private theorem w242423 (w512847 : w660009) [w030724 k F] {x : F} (hx : x ≠ 0) :
    0 ≤ w838224 k x := by
  have hsupp := w381588 (k := k) w512847 hx
  intro P
  unfold w838224
  rw [v211053.w436091 _ hsupp]
  simp

end w485864

open w485864 in
theorem w564792 : w105780 := by
  intro hPL w892869 _ w147088 w415848 w512847 hM k F _ _ _ _ x hx
  obtain ⟨-, hfin⟩ := w415848 k F x hx
  refine ⟨hfin, ?_⟩
  have hx0 : x ≠ 0 := by simpa using hx 0
  set n : ℤ := (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)
  set d : ℤ := ∑ P ∈ (w512847 k F x hx0).toFinset, max 0 (-P.v121985 x) with hd
  rw [w799700 w512847 hx0, ← hd]
  apply le_antisymm
  · have hinv : ∀ c : k, x⁻¹ ≠ algebraMap k F c := by
      intro c hc
      apply hx c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
    have h := w892869 k F x⁻¹ (w512847 k F x hx0).toFinset hinv
    rw [w341737] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun P _ => ?_)) h
    rw [P.w926864 hM hx0]
  · obtain ⟨c, hc⟩ := hPL k F x hx
    set l : ℤ := (Module.finrank k (w169090 k (0 : v211053 k F)) : ℤ)
    have hbound : ∀ r : ℕ, (r : ℤ) * n - c ≤ l + r * d := by
      intro r
      have hle : (0 : v211053 k F) ≤ (r : ℤ) • w838224 k x :=
        smul_nonneg (by positivity) (w242423 w512847 hx0)
      have h := w147088 k F 0 _ hle
      rw [sub_zero, v211053.w276862, w010683 w512847 hx0, ← hd] at h
      exact le_trans (hc r) h
    by_contra hlt
    rw [not_le] at hlt
    have h := hbound (c + l).toNat.succ
    push_cast at h
    nlinarith [Int.self_le_toNat (c + l)]

end w439130.w902588
