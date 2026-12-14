import P.M12227

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w439130.w906888.v602443.w514021
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 w357961.w904492 v747052.Sub

namespace w018014
variable (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w477330 (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.tow058570.v968609 S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, v089970 A.M.W (w223589 A.F e) x = fun k => x (e.symm k) :=
    w216599 e.symm _ (fun k => by simp [w223589]) fun k i hi => by
      simp only [w223589, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (w998530 fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem w769495 [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => w998530 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.tow058570.v968609 S := eq S ▸ v747052.v968609.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (v747052.v968609.w530411 hS hS)
  rw [eq (v747052.Sub.map _ _), ← eq S, A.dg.w530411 S S hS hS] at h
  linarith

theorem w195057 (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.tow058570.v968609 (S j)) →
    A.dg.deg (v747052.Sub.v361912 S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.tow058570.v968609 (S j)) → A.dg.deg (v747052.Sub.v361912 S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine w477330 A ((Equiv.refl ι).prodCongr e) (v747052.v968609.v361912 fun j => hS (e j)) fun x => ?_
    rw [v089462, v089462]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (w769495 A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.tow058570.v968609 (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.w530411 _ _ (hS none) (v747052.v968609.v361912 hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine w477330 A e (v747052.v968609.w530411 (hS none) (v747052.v968609.v361912 hS')) fun x => ?_
    rw [v089462, w509559, v089462, Option.forall]
    rfl

theorem w296861 {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.tow058570.v968609 (U j)) :
    A.dg.deg (w904492.w264436 U) = ∑ j, A.dg.deg (U j) := by
  rw [← w195057 A ι U h]
  refine w477330 A (Equiv.uniqueProd ι Unit) (v747052.v968609.v361912 h) fun x => ?_
  rw [v089462, w904492.w380618]
  rfl

theorem w135169 (y : A.M.F) {R : ℕ} (hy : w327685 y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.v957260 (y.step ((R : ℝ) - j)) := by
  rw [v166225.D, hy.w266065 A.v957260 A.w978364 A.w379882,
    w982506.w988747 R fun a => A.v957260 (y.step a)]

end w018014

open w018014 in
theorem w387501 : w018014 := by
  intro A k E
  rw [w982506.lam, w296861 A (U := fun i : w982506.w775258 E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [w135169 A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end w439130.w906888.v602443.w514021
