module
public import P.M28522
public import P.M40724

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem w446269 (m : ℕ) (k : Fin (m + 1)) :
    LinearIndependent K fun i => w865166 (K := K) m (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, w654377, w391614⟩ : ∃ G : Fin (m + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • w865166 (K := K) m r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, w654377, zero_smul, zero_add]
    simpa only [w391614] using hg
  have w721131 : ∀ j : Fin m, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, w865166, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ w654377
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := w721131 s
      rw [w654377, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := w721131 j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← w391614 i]
  exact hG _

theorem w398658 {m : ℕ} (y : Fin m → K) : w865166 m 0 ⬝ᵥ y = ∑ l, y l := by
  simp [dotProduct, w865166]

theorem w679407 {m : ℕ} (y : Fin m → K) (j : Fin m) :
    w865166 m j.succ ⬝ᵥ y = y j := by
  simp [dotProduct, w865166, Fin.succ_ne_zero, Fin.succ_inj]

theorem w596312 {m : ℕ} (F : Fin (m + 1) → ℝ) (p : Fin (m + 1)) :
    ∑ i : Fin m, F (p.succAbove i) = ∑ j : Fin m, F j.succ + (F 0 - F p) := by
  have h1 := Fin.sum_univ_succAbove F p
  have h2 := Fin.sum_univ_succ F
  linarith

theorem w504821 {m : ℕ} (y : Fin m → K) (hy : ∀ l, y l ≠ 0)
    (T : Finset (FinitePlace K)) (hT : ∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T)
    (hm : 0 < m) :
    (∑ w : InfinitePlace K, ∑ j : Fin m, (w.mult : ℝ) * Real.log (w467041 w y / w (y j))) +
      ∑ v ∈ T, ∑ j : Fin m, Real.log (w369295 v y / v (y j)) = m * Real.log (w126728 y) := by
  classical
  let U : Finset (FinitePlace K) := T ∪ Finset.univ.biUnion fun l =>
    (show (Function.mulSupport fun v : FinitePlace K => v (y l)).Finite from
      FinitePlace.hasFiniteMulSupport (hy l)).toFinset
  have hTU : T ⊆ U := Finset.subset_union_left
  have hU : ∀ l, ∀ v, v ∉ U → v (y l) = 1 := by
    intro l v w573381
    by_contra h
    exact w573381 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by simpa using h⟩))
  have hy0 : y ≠ 0 := fun h => hy ⟨0, hm⟩ (congrFun h _)
  have hI : ∀ w : InfinitePlace K, 0 < w467041 w y := fun w =>
    (InfinitePlace.pos_iff.mpr (hy ⟨0, hm⟩)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun i => w (y i))) ⟨0, hm⟩)
  have hF : ∀ v : FinitePlace K, 0 < w369295 v y := fun v =>
    (FinitePlace.pos_iff.mpr (hy ⟨0, hm⟩)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun i => v (y i))) ⟨0, hm⟩)
  have w313712 : ∀ v, v ∉ U → w369295 v y = 1 := fun v w573381 =>
    w170864 hy0 v fun i _ => hU i v w573381
  have hoff : ∀ v, v ∉ T → ∀ j, w369295 v y = v (y j) := by
    intro v w573381 j
    have heq : ∀ l, v (y l) = v (y j) := fun l => by
      by_contra h
      exact w573381 (hT v ⟨l, j, h⟩)
    haveI : Nonempty (Fin m) := ⟨j⟩
    unfold w369295
    simp only [heq]
    exact ciSup_const
  have hsplit : ∀ f : FinitePlace K → ℝ, ∑ v ∈ U, f v = ∑ v ∈ U \ T, f v + ∑ v ∈ T, f v :=
    fun f => (Finset.sum_sdiff hTU).symm
  have hR := w347251 y U hI hF w313712
  have hj : ∀ j, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w467041 w y / w (y j))) +
      ∑ v ∈ T, Real.log (w369295 v y / v (y j)) = Real.log (w126728 y) := by
    intro j
    have hP := w234214 (hy j) U (fun v w573381 => hU j v w573381)
    have w921550 : ∑ v ∈ U \ T, Real.log (w369295 v y) = ∑ v ∈ U \ T, Real.log (v (y j)) :=
      Finset.sum_congr rfl fun v w573381 => by rw [hoff v (Finset.mem_sdiff.mp w573381).2 j]
    have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w467041 w y / w (y j)) =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w467041 w y) -
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (y j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by
        rw [Real.log_div (hI w).ne' (InfinitePlace.pos_iff.mpr (hy j)).ne', mul_sub]
    have e2 : ∑ v ∈ T, Real.log (w369295 v y / v (y j)) =
        ∑ v ∈ T, Real.log (w369295 v y) - ∑ v ∈ T, Real.log (v (y j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ =>
        Real.log_div (hF v).ne' (FinitePlace.pos_iff.mpr (hy j)).ne'
    rw [hsplit] at hP
    rw [hR, hsplit, w921550, e1, e2]
    linarith
  have c1 : (∑ w : InfinitePlace K, ∑ j : Fin m, (w.mult : ℝ) * Real.log (w467041 w y / w (y j))) =
      ∑ j : Fin m, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w467041 w y / w (y j)) :=
    Finset.sum_comm
  have c2 : (∑ v ∈ T, ∑ j : Fin m, Real.log (w369295 v y / v (y j))) =
      ∑ j : Fin m, ∑ v ∈ T, Real.log (w369295 v y / v (y j)) :=
    Finset.sum_comm
  rw [c1, c2, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => hj j]
  simp

theorem w383989 : w678496 := by
  intro K _ _ m hm y hy hu T hT w
  classical
  have hm0 : 0 < m := by omega
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, w (y l) = w467041 w y := exists_eq_ciSup_of_finite
  refine ⟨fun w' => (if w' = w then l₀.succ else 0 : Fin (m + 1)).succAbove,
    fun _ => (0 : Fin (m + 1)).succAbove,
    ⟨fun w' => w446269 m _,
      fun _ _ => w446269 m 0⟩, ?_⟩
  have hinf : ∀ w' : InfinitePlace K, ∑ i : Fin m, (w'.mult : ℝ) * Real.log (w467041 w' y /
      w' (w865166 m ((if w' = w then l₀.succ else 0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, (w'.mult : ℝ) * Real.log (w467041 w' y / w' (y j)) +
        if w' = w then (w.mult : ℝ) * Real.log (w467041 w y / w (∑ l, y l)) else 0 := by
    intro w'
    have h := w596312
      (fun r => (w'.mult : ℝ) * Real.log (w467041 w' y / w' (w865166 m r ⬝ᵥ y)))
      (if w' = w then l₀.succ else 0)
    rw [h]
    simp only [w679407, w398658]
    by_cases hw : w' = w
    · rw [if_pos hw, if_pos hw, hw, w679407, ← hl₀,
        div_self ((InfinitePlace.pos_iff (w := w)).mpr (hy l₀)).ne', Real.log_one, mul_zero, sub_zero]
    · rw [if_neg hw, if_neg hw, w398658, sub_self]
  have hfin : ∀ v : FinitePlace K, ∑ i : Fin m,
      Real.log (w369295 v y / v (w865166 m ((0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, Real.log (w369295 v y / v (y j)) := by
    intro v
    simp only [Fin.succAbove_zero_apply, w679407]
  have key := w504821 y hy T hT hm0
  unfold w032363 v818239
  simp only [hinf, hfin]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ w), add_right_comm, key]
  apply le_of_eq
  ring

end w439130.v447140.v804606
