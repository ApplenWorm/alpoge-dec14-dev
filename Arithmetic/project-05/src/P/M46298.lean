import P.M67267

noncomputable section
namespace w439130.v861911.w428741
open NumberField Height Module AdmissibleAbsValues

namespace w362614

lemma w727864 {F : Type} [Field F] [AdmissibleAbsValues F] {ι : Type} [Finite ι] {x : ι → F}
    (hx : x ≠ 0) : (fun v : nonarchAbsVal (K := F) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| Function.ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := F) ↦ ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert! this with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  fun_prop (disch := grind)

lemma w914649 {F : Type} [Field F] {κ : Type} [Fintype κ] (v : AbsoluteValue F ℝ) (b : κ → F) :
    max 1 (⨆ i, v (b i)) ≤ ⨆ j, v (Sum.elim (fun _ : Unit => (1 : F)) b j) := by
  have hbdd : BddAbove (Set.range fun j => v (Sum.elim (fun _ : Unit => (1 : F)) b j)) :=
    Finite.bddAbove_range _
  refine max_le ?_ ?_
  · simpa using le_ciSup hbdd (Sum.inl ())
  · exact Real.iSup_le (fun i => by simpa using le_ciSup hbdd (Sum.inr i))
      (Real.iSup_nonneg fun j => v.nonneg _)

end w362614

open w362614 in
theorem w421521 : w362614 := by
  intro F _ _ ι κ _ _ u b A E hA w075085 hnon
  set w : Unit ⊕ κ → F := Sum.elim (fun _ => 1) b
  have w671926 : 0 < A := by linarith
  rcases eq_or_ne u 0 with rfl | hu
  · rw [logHeight_zero]
    have h1 := logHeight_nonneg w
    have h2 : 0 ≤ Real.log A := Real.log_nonneg hA
    positivity
  have hw0 : w ≠ 0 := fun h => one_ne_zero (congrFun h (Sum.inl ()))
  have hM (v : AbsoluteValue F ℝ) : 0 ≤ ⨆ j, v (w j) := Real.iSup_nonneg fun j => v.nonneg _
  have w462571 (v : AbsoluteValue F ℝ) : max 1 (⨆ i, v (b i)) ^ E ≤ (⨆ j, v (w j)) ^ E :=
    pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (w914649 v b) E
  have w874681 : ∀ v ∈ archAbsVal (K := F), ⨆ k, v (u k) ≤ A * (⨆ j, v (w j)) ^ E := fun v w573381 =>
    Real.iSup_le (fun k => (w075085 v w573381 k).trans (mul_le_mul_of_nonneg_left (w462571 v) w671926.le))
      (mul_nonneg w671926.le (pow_nonneg (hM v) E))
  have h1 : (archAbsVal.map fun v => ⨆ k, v (u k)).prod ≤
      A ^ finrank ℚ F * (archAbsVal.map fun v => ⨆ j, v (w j)).prod ^ E := by
    calc _ ≤ (archAbsVal.map fun v => A * (⨆ j, v (w j)) ^ E).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg fun k => v.nonneg _) w874681
      _ = _ := by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.prod_map_pow,
          ← totalWeight, totalWeight_eq_finrank]
  have h2 : ∏ᶠ v : nonarchAbsVal (K := F), ⨆ k, v.val (u k) ≤
      (∏ᶠ v : nonarchAbsVal (K := F), ⨆ j, v.val (w j)) ^ E := by
    rw [finprod_pow (w727864 hw0)]
    exact finprod_le_finprod₀ (w727864 hu) (fun v => Real.iSup_nonneg fun k => v.val.nonneg _)
      ((w727864 hw0).pow E) fun v =>
        Real.iSup_le (fun k => (hnon v.val v.2 k).trans (w462571 v.val)) (pow_nonneg (hM _) E)
  have hu' : mulHeight u ≤ A ^ finrank ℚ F * mulHeight w ^ E := by
    rw [Height.mulHeight_eq hu, Height.mulHeight_eq hw0, mul_pow, ← mul_assoc]
    exact mul_le_mul h1 h2 (finprod_nonneg fun v => Real.iSup_nonneg fun k => v.val.nonneg _)
      (mul_nonneg (pow_nonneg w671926.le _) (pow_nonneg (Multiset.prod_nonneg fun x hx => by
        obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx; exact hM v) _))
  calc logHeight u = Real.log (mulHeight u) := rfl
    _ ≤ Real.log (A ^ finrank ℚ F * mulHeight w ^ E) := Real.log_le_log (mulHeight_pos u) hu'
    _ = _ := by
      rw [Real.log_mul (pow_pos w671926 _).ne' (pow_pos (mulHeight_pos w) E).ne', Real.log_pow, Real.log_pow]
      rfl

end w439130.v861911.w428741
