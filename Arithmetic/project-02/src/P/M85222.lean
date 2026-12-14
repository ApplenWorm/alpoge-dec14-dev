module
public import P.M01166

public section

namespace w439130.w250134.v370472

variable {ι L : Type} [Field L] {v : AbsoluteValue L ℝ} {a : ι → L}

private theorem w032573 (ha : Function.Injective a) {κ : ℝ} {i j k l : ι}
    (w794563 : k ≠ l) (h : v (a i - a j) ≤ κ * v (a k - a l)) : (i, j, k, l) ∈ w331140 v a κ := by
  have hpos : 0 < v (a k - a l) := v.pos (sub_ne_zero.2 (ha.ne w794563))
  refine ⟨w794563, ?_⟩
  rw [w252216, map_div₀, div_le_iff₀ hpos]
  exact h

private theorem w876686 [DecidableEq ι] (ha : Function.Injective a) {w568087 κ : ℝ} (hκ : w568087 ≤ κ)
    (w217862 : w268933 v a w568087) (w631905 : ∀ x y : L, v y ≤ w568087 * v x → v (x + y) ≤ κ * v x)
    (T : Finset ι) :
    (∀ l₁ ∈ T, ∀ l₂ ∈ T, ∀ l₃ ∈ T, ∀ l ∉ T, v (a l₁ - a l₂) ≤ w568087 * v (a l - a l₃)) →
      ∀ i ∈ T, w733139 (w331140 v a κ) T i := by
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hT i hi
  rcases lt_or_ge T.card 2 with hc | hc
  · obtain rfl : T = {i} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hi, fun x hx => Finset.card_le_one.1 (by omega) x hx i hi⟩
    exact w733139.leaf i
  obtain ⟨A, w074880, hA, w146135, hsplit⟩ := w217862 T hc
  obtain ⟨A', w473207, w323635, ⟨j, w500573⟩, w168253⟩ : ∃ A' ⊆ T, i ∉ A' ∧ A'.Nonempty ∧
      ∀ l ∈ A', ∀ l' ∈ T \ A', ∀ m ∈ T, ∀ m' ∈ T, v (a m - a m') ≤ w568087 * v (a l - a l') := by
    by_cases w050955 : i ∈ A
    · refine ⟨T \ A, Finset.sdiff_subset, fun h => (Finset.mem_sdiff.1 h).2 w050955, w146135, ?_⟩
      rw [Finset.sdiff_sdiff_eq_self w074880]
      intro l hl l' hl' m hm m' hm'
      rw [v.map_sub (a l)]
      exact hsplit l' hl' l hl m hm m' hm'
    · exact ⟨A, w074880, w050955, hA, hsplit⟩
  have w415066 := w473207 w500573
  have w012664 : i ∈ T \ A' := Finset.mem_sdiff.2 ⟨hi, w323635⟩
  have mem {x y z w : ι} (hzw : z ≠ w) (h : v (a x - a y) ≤ w568087 * v (a z - a w)) :
      (x, y, z, w) ∈ w331140 v a κ :=
    w032573 ha hzw (h.trans (mul_le_mul_of_nonneg_right hκ (v.nonneg _)))
  refine w733139.node w473207 w323635 w500573
    ⟨fun h => w323635 (h ▸ w500573), hi, w415066, fun l hl => ?_, fun l hl => ?_⟩
    (fun l hl => ⟨fun l' hl' => ?_, fun l' hl' => ?_⟩)
    (ih _ (Finset.sdiff_ssubset w473207 ⟨j, w500573⟩) ?_ i w012664)
    (ih _ ((Finset.ssubset_iff_of_subset w473207).2 ⟨i, hi, w323635⟩) ?_ j w500573)
  · exact mem (fun h => w323635 (h ▸ w500573)) (w168253 j w500573 i w012664 l hl i hi)
  · exact mem (fun h => hl (h ▸ hi)) (hT j w415066 i hi i hi l hl)
  · exact mem (fun h => (Finset.mem_sdiff.1 hl').2 (h ▸ hl)) (w168253 l hl l' hl' j w415066 i hi)
  · have w180663 := w473207 hl
    refine w032573 ha (fun h => hl' (h ▸ w180663)) ?_
    have h := w631905 (a l' - a l) (a l - a i) (hT l w180663 i hi l w180663 l' hl')
    rwa [sub_add_sub_cancel] at h
  · intro l₁ h₁ l₂ h₂ l₃ h₃ l hl
    by_cases w180663 : l ∈ T
    · have w985037 : l ∈ A' := by
        by_contra h
        exact hl (Finset.mem_sdiff.2 ⟨w180663, h⟩)
      exact w168253 l w985037 l₃ h₃ l₁ (Finset.mem_sdiff.1 h₁).1 l₂ (Finset.mem_sdiff.1 h₂).1
    · exact hT l₁ (Finset.mem_sdiff.1 h₁).1 l₂ (Finset.mem_sdiff.1 h₂).1 l₃
        (Finset.mem_sdiff.1 h₃).1 l w180663
  · intro l₁ h₁ l₂ h₂ l₃ h₃ l hl
    by_cases w180663 : l ∈ T
    · rw [v.map_sub (a l)]
      exact w168253 l₃ h₃ l (Finset.mem_sdiff.2 ⟨w180663, hl⟩) l₁ (w473207 h₁) l₂ (w473207 h₂)
    · exact hT l₁ (w473207 h₁) l₂ (w473207 h₂) l₃ (w473207 h₃) l w180663

theorem w268127 : w191908 := by
  intro ι _ _ L _ v a w568087 κ ha hκ w217862 w631905 i
  exact w876686 ha hκ w217862 w631905 Finset.univ
    (fun _ _ _ _ _ _ l hl => absurd (Finset.mem_univ l) hl) i (Finset.mem_univ i)

end w439130.w250134.v370472
