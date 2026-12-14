import P.M10298
import P.M00694
set_option autoImplicit false

open Matrix
open Fintype (card)
namespace w249175.P.w843713
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem v121055 (hk : w678707) {x : ι → Q} {y : κ → Q} (h : ∀ j, ∃ i, y j = x i ∨ y j = -x i) : ht y ≤ ht x :=
  (hk ι κ x y).2.2.2.2.2.1 fun j => .inr ((h j).imp fun _ e => e.elim (fun e => ⟨1, IsOfFinOrder.one, by rw [e, one_mul]⟩)
    fun e => ⟨-1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by rw [e, neg_one_mul]⟩)

theorem w581994 (hk : w678707) (G : Matrix κ ι Q) {B : ℝ} (h : ∀ i, ht (v122109 (G i)) ≤ B) : ht (v122109 fun p : κ × ι => G p.1 p.2) ≤ card κ * B := by
  classical
  have : ∀ s : Finset κ, ht (v122109 fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1) ≤ s.card * B := fun s => by
    induction s using Finset.induction_on with
    | empty => exact (v121055 hk (x := v454453 0 (1 : Unit → Q)) fun j => ⟨Fin.elim0, .inl (by cases j <;> simp [v122109, v454453])⟩).trans_eq ((hk Unit Unit 1 1).2.2.2.2.1 0 |>.trans (by simp))
    | insert a s n ih =>
      refine (v121055 hk (x := v122109 (Sum.elim (G a) fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1)) ?_).trans ((hk _ _ _ _).2.2.2.2.2.2.1.trans ?_)
      · rintro (_ | ⟨i, j⟩)
        · exact ⟨none, .inl rfl⟩
        by_cases e : i = a
        · exact ⟨some (.inl j), .inl (by simp [v122109, e])⟩
        · exact ⟨some (.inr (i, j)), .inl (by simp [v122109, e])⟩
      · rw [Finset.card_insert_of_notMem n]
        push_cast
        linarith [h a]
  simpa using this Finset.univ

end w249175.P.w843713

theorem w249175.P.w651116 (w420966 : w249175.w573538) (hk : w249175.w678707) (lin : w249175.w013658) (w626225 : w249175.w392073) : w249175.w640528 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ m => w249175.P.w843713.v537254 w420966 hk lin w626225 (fun _ _ _ _ G _ => w249175.P.w843713.w581994 hk G) m
