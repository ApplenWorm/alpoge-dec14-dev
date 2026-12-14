import P.M16422

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

open scoped Classical in
def w787420 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : ℂ) : ℂ[X] :=
  ∑ i, if β i = b then Q i else 0

theorem w993574 {s : ℕ} {β : Fin s → ℂ} (Q : Fin s → ℂ[X]) (hβ : Function.Injective β)
    (j : Fin s) : w787420 β Q (β j) = Q j := by
  unfold w787420
  rw [Finset.sum_eq_single j (fun i _ hij => ite_eq_right fun h => hij (hβ h))
    (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl]

theorem w213793 {s : ℕ} {β : Fin s → ℂ} (Q : Fin s → ℂ[X]) {b : ℂ}
    (hb : ¬ ∃ i, β i = b) : w787420 β Q b = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hb ⟨i, h⟩

theorem w722798 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (S : Finset ℂ)
    (hS : ∀ i, β i ∈ S) (m : ℕ) :
    ∑ b ∈ S, (w787420 β Q b).eval (m : ℂ) * b ^ m = w321188 β Q m := by
  classical
  unfold w787420 w321188
  simp_rw [Polynomial.eval_finsetSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [apply_ite (Polynomial.eval (m : ℂ)), Polynomial.eval_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (hS i)]

theorem v450144 (w418712 : w572932) (S : Finset ℂ) (hS : (0 : ℂ) ∉ S)
    (R : ℂ → ℂ[X]) (h : ∀ m : ℕ, ∑ b ∈ S, (R b).eval (m : ℂ) * b ^ m = 0) :
    ∀ b ∈ S, R b = 0 := by
  intro b hb
  let e : S ≃ Fin S.card := S.equivFin
  have key := w418712 S.card (fun i => (e.symm i : ℂ)) (fun i => R (e.symm i))
    (Subtype.val_injective.comp e.symm.injective)
    (fun i hi => hS (by rw [← hi]; exact (e.symm i).2))
    (fun m => by
      show ∑ i, (R (e.symm i : ℂ)).eval (m : ℂ) * ((e.symm i : ℂ)) ^ m = 0
      rw [Equiv.sum_comp e.symm (fun x : S => (R x).eval (m : ℂ) * (x : ℂ) ^ m),
        Finset.sum_coe_sort S (fun b => (R b).eval (m : ℂ) * b ^ m)]
      exact h m)
  simpa using key (e ⟨b, hb⟩)

theorem w002088 (w418712 : w572932) {u : ℕ → ℤ} {L r s s' : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {β' : Fin s' → ℂ} {Q' : Fin s' → ℂ[X]}
    (h : w467722 u L r β Q) (h' : w467722 u L r β' Q') (i : Fin s) :
    ∃ j, β' j = β i ∧ Q' j = Q i := by
  classical
  let S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β'
  have hmem : ∀ j, β j ∈ S := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem β (Finset.mem_univ j))
  have w455385 : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem β' (Finset.mem_univ j))
  have h0 : (0 : ℂ) ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    exact ⟨h.2.1, h'.2.1⟩
  have hz := v450144 w418712 S h0 (fun b => w787420 β Q b - w787420 β' Q' b)
    (fun m => by
      simp_rw [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib, w722798 β Q S hmem,
        w722798 β' Q' S w455385, ← h.2.2.2 m, ← h'.2.2.2 m, sub_self])
    (β i) (hmem i)
  have heq : w787420 β' Q' (β i) = Q i := by
    rw [← w993574 Q h.1 i]
    exact (sub_eq_zero.mp hz).symm
  by_cases hb : ∃ j, β' j = β i
  · obtain ⟨j, hj⟩ := hb
    exact ⟨j, hj, by rw [← w993574 Q' h'.1 j, hj, heq]⟩
  · exact absurd (heq.symm.trans (w213793 Q' hb)) (h.2.2.1 i)

theorem w349174 : w357448 := by
  intro w418712 w259668 k H a u hu r hr s β Q w365541
  obtain ⟨s', β', Q', w249287, w795580, w432456, hconj⟩ := w259668 k H a u hu r hr
  have back : ∀ j, ∃ i, β i = β' j ∧ Q i = Q' j := w002088 w418712 w249287 w365541
  choose f hf1 hf2 using w002088 w418712 w365541 w249287
  have finj : Function.Injective f := fun i i' hii => w365541.1 (by rw [← hf1 i, ← hf1 i', hii])
  refine ⟨?_, ⟨w365541.2.1, fun i j hij m hm => ?_⟩, fun i => ?_⟩
  · calc ∑ i, ((Q i).natDegree + 1)
          = ∑ j ∈ Finset.univ.image f, ((Q' j).natDegree + 1) := by
            rw [Finset.sum_image fun x _ y _ hxy => finj hxy]
            simp_rw [hf2]
      _ ≤ ∑ j, ((Q' j).natDegree + 1) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ k := w795580
  · rw [← hf1 i, ← hf1 j]
    exact w432456.2 (f i) (f j) (fun h => hij (finj h)) m hm
  · obtain ⟨j', w085855, w756781⟩ := hconj (f i)
    obtain ⟨j, hj1, hj2⟩ := back j'
    exact ⟨j, by rw [hj1, w085855, hf1], by rw [hj2, w756781, hf2]⟩

end w439130.v447140.v204334
