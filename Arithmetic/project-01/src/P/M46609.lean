import P.M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem w574061 : w050044 → w684856 → w248003 := by
  intro w605979 w552165 L _ m O₁ O₂ w056596 c₁ c₂ w795580 h
  have w169351 := fun G : L[X][X] => w605979 L m m 0 0 G 0
  have c₁' := (w169351 O₁).2.2.2.2.2.2.2.2.2.1 _ c₁
  have flip : ∀ O : L[X][X], w030724 m O → ∀ x y, x ∈ w715738 (swap O) y ↔ y ∈ w715738 O x := fun O c x y => by
    rw [(w552165 L m _ y ((w169351 O).2.2.2.2.2.2.2.2.2.1 _ c)).2.2, (w552165 L m _ x c).2.2, ← (w169351 O).2.2.2.2.2.2.1 (x, y)]
    rfl
  set n := w901615 O₁ * w166291 O₂ with hn
  let c : L → ℕ := fun x' => ∑ v ∈ w056596, ∑ y ∈ w715738 O₁ v, if x' ∈ w715738 (swap O₂) y then 1 else 0
  have sub : ∀ v ∈ w056596, ∀ y ∈ w715738 O₁ v, (w056596.filter fun x' => x' ∈ w715738 (swap O₂) y) = w715738 (swap O₂) y := by
    intro v w573381 y hy
    ext x'
    exact ⟨fun h' => (mem_filter.1 h').2, fun h' => mem_filter.2 ⟨(h v w573381).2 x' ⟨y, hy, h'⟩, h'⟩⟩
  have total : ∑ x' ∈ w056596, c x' = ∑ w978001 ∈ w056596, n := by
    rw [sum_comm]
    refine sum_congr rfl fun v w573381 => ?_
    rw [sum_comm, hn, ← (h v w573381).1.1, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    rw [← card_filter, sub v w573381 y hy, (h v w573381).1.2 y hy]
  have le : ∀ x' ∈ w056596, c x' ≤ n := by
    intro x' _
    have e : c x' = ∑ v ∈ w056596, ∑ y ∈ w715738 O₂ x', if v ∈ w715738 (swap O₁) y then 1 else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← card_filter, ← card_filter]
      congr 1
      ext y
      simp only [mem_filter, flip O₁ c₁, flip O₂ c₂, and_comm]
    rw [e, sum_comm]
    calc _ ≤ ∑ _y ∈ w715738 O₂ x', w166291 O₁ := sum_le_sum fun y _ => by
          rw [← card_filter, ← (w169351 O₁).2.2.2.2.2.2.2.2.1]
          exact (card_le_card fun v w573381 => (mem_filter.1 w573381).2).trans (w552165 L m _ y c₁').2.1
      _ ≤ w166291 O₁ * w901615 O₂ := by
          rw [sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (w552165 L m _ x' c₂).2.1
      _ ≤ n := w795580
  have eq := (sum_eq_sum_iff_of_le le).1 total
  unfold w353116
  rw [sum_sub_distrib, sub_eq_zero, ← hn]
  calc ∑ v ∈ w056596, (n : L) * v = ∑ x' ∈ w056596, ∑ v ∈ w056596, ∑ y ∈ w715738 O₁ v, if x' ∈ w715738 (swap O₂) y then x' else 0 := by
        refine sum_congr rfl fun x' hx' => ?_
        rw [← eq x' hx']
        simp only [c, Nat.cast_sum, sum_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun v w573381 => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y hy => ?_
        rw [← sum_filter, sub v w573381 y hy]

theorem w727708 : v683949 := by
  intro L _ _ O₁ O₂ w056596 w713276 h
  obtain ⟨φ⟩ : Nonempty (L →+* ℂ) := inferInstance
  obtain ⟨v, w573381, hmax⟩ := exists_max_image w056596 (fun v => Complex.normSq (φ v)) w713276
  refine ⟨v, w573381, fun h0 => ?_⟩
  obtain ⟨full, ⟨v', ⟨y', hy', hv'⟩, hne'⟩, closed⟩ := h v w573381
  have e : ∑ y ∈ w715738 O₁ v, ∑ x' ∈ w715738 (swap O₂) y, (v - x') = 0 := by
    refine Eq.trans ?_ h0
    have : ∀ y ∈ w715738 O₁ v, ∑ x' ∈ w715738 (swap O₂) y, (v - x') = (w166291 O₂ : L) * v - ∑ x' ∈ w715738 (swap O₂) y, x' :=
      fun y hy => by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, full.2 y hy]
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, full.1, w353116, Nat.cast_mul, mul_assoc]
  let t : L →+ ℝ := Complex.reAddGroupHom.comp ((AddMonoidHom.mulLeft (starRingEnd ℂ (φ v))).comp φ.toAddMonoidHom)
  have ht : ∀ x' ∈ w056596, Complex.normSq (φ v - φ x') ≤ 2 * t (v - x') := by
    intro x' hx'
    have := hmax x' hx'
    simp only [Complex.normSq_apply] at this
    simp [t, Complex.normSq_apply]
    nlinarith
  have t0 : ∀ y ∈ w715738 O₁ v, ∀ x' ∈ w715738 (swap O₂) y, 0 ≤ t (v - x') := fun y hy x' hx' => by
    linarith [ht x' (closed x' ⟨y, hy, hx'⟩), Complex.normSq_nonneg (φ v - φ x')]
  have e' := congrArg t e
  simp only [map_sum, map_zero] at e'
  have z := (sum_eq_zero_iff_of_nonneg (t0 y' hy')).1
    ((sum_eq_zero_iff_of_nonneg fun y hy => sum_nonneg (t0 y hy)).1 e' y' hy') v' hv'
  have := ht v' (closed v' ⟨y', hy', hv'⟩)
  rw [z, mul_zero] at this
  exact hne' (φ.injective (sub_eq_zero.1 (Complex.normSq_eq_zero.1 (le_antisymm this (Complex.normSq_nonneg _))))).symm

end w018216.v568754
