import P.M01563

noncomputable section

namespace w439130.w034418.w733592

open w902588 v581810 Height w647378 IntermediateField Module
open scoped Classical NNReal

namespace w111828

variable {L Ω K : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem w075611 {x y : ℝ≥0} (hx : 1 ≤ x) (hy : 1 ≤ y) : Real.log (x ⊔ y : ℝ≥0) = max (Real.log x) (Real.log y) := by
  have h : ∀ {x y : ℝ≥0}, 1 ≤ x → x ≤ y → Real.log x ≤ Real.log y := fun h1 h2 =>
    Real.log_le_log (by exact_mod_cast one_pos.trans_le h1) (by exact_mod_cast h2)
  rcases le_total x y with e | e
  · rw [sup_eq_right.2 e, max_eq_right (h hx e)]
  · rw [sup_eq_left.2 e, max_eq_left (h hy e)]

theorem w483367 (x : ℝ≥0) : Real.log (1 ⊔ x : ℝ≥0) = max 0 (-w553964 x) := by
  rw [w553964, neg_neg]
  rcases le_total 1 x with e | e
  · rw [w075611 le_rfl e]; simp
  · rw [sup_eq_left.2 e, max_eq_left (Real.log_nonpos x.coe_nonneg (by exact_mod_cast e))]; simp

theorem v826187 (v : K → ℝ≥0) (a : K) : size v {a} = 1 ⊔ v a := by simp [size]

theorem w945460 (hM : w476863 L t) (a : Ω) : v114827 fun b : w267866 L t => Real.log (1 ⊔ b.1 a : ℝ≥0) := by
  simp only [w483367]
  by_cases h : a = 0
  · simpa [h, w299637, Pi.zero_def] using w702783 (L := L) (t := t)
  · exact hM.map₂ (fun x _ => max 0 (-x)) _ _ (by simp) (hM.product a h).1 (hM.product a h).1

theorem v717013 (hM : w476863 L t) (i : K → Ω) (A : Finset K) :
    (v114827 fun b : w267866 L t => Real.log (size (fun a => b.1 (i a)) A)) ∧
      ∀ b : w267866 L t, Real.log (size (fun a => b.1 (i a)) A) ≤ ∑ a ∈ A, Real.log (1 ⊔ b.1 (i a) : ℝ≥0) := by
  induction A using Finset.induction_on with
  | empty => simpa [size, Pi.zero_def] using w702783 (L := L) (t := t)
  | insert a A ha ih =>
    have h1 : ∀ b : w267866 L t, Real.log (size (fun a => b.1 (i a)) (insert a A)) =
        max (Real.log (1 ⊔ b.1 (i a) : ℝ≥0)) (Real.log (size (fun a => b.1 (i a)) A)) := fun b => by
      rw [← w075611 le_sup_left (show 1 ≤ size _ A from le_sup_left), size, size, Finset.sup_insert,
        sup_sup_distrib_left]
    simp only [h1]
    refine ⟨hM.map₂ max _ _ (by simp) (w945460 hM _) ih.1, fun b => ?_⟩
    have h2 : ∀ x : ℝ≥0, 0 ≤ Real.log (1 ⊔ x : ℝ≥0) := fun x => w483367 x ▸ le_max_left _ _
    rw [Finset.sum_insert ha]
    exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => h2 _)) (le_add_of_nonneg_of_le (h2 _) (ih.2 b))

end w111828

open w111828 in
theorem w577232 : w079633 := by
  intro H L Ω K _ _ _ t ht i A
  have hM := H.w246212.mean L Ω t ht
  obtain ⟨h1, h2⟩ := hM.w327158.v078602 hM.both A _ fun a _ => w945460 hM (i a)
  simp only [w034418.ht, v826187, id]
  rw [← h2]
  exact hM.w327158.mono hM.both (v717013 hM i A).1 h1 fun b => by simpa only [Finset.sum_apply] using (v717013 hM i A).2 b

end w439130.w034418.w733592
