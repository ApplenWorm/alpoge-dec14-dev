import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M72952
import P.M77920
import P.M57335

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K

def w716689 (g r a b : ℕ) : Prop := ∀ i ∈ List.range g,
  (r : ℤ) ∣ 4 * (((b / r ^ g / r ^ i % r : ℕ) : ℤ) - ((a / r ^ g / r ^ i % r : ℕ) : ℤ)) ∧
  (r : ℤ) ∣ 4 * (((b % r ^ g / r ^ i % r : ℕ) : ℤ) - ((a % r ^ g / r ^ i % r : ℕ) : ℤ))

theorem w904510 {r : ℕ} (x y : Fin r) : 4 • (((x : ℕ) : ℚ) / r - ((y : ℕ) : ℚ) / r) ∈ AddSubgroup.zmultiples (1 : ℚ) ↔
    (r : ℤ) ∣ 4 * (((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)) := by
  have w575353 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.pos.ne'
  rw [AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun k => ?_
  rw [zsmul_one, nsmul_eq_mul, ← sub_div, ← mul_div_assoc, eq_div_iff w575353, ← Int.cast_inj (α := ℚ), eq_comm]
  push_cast
  rw [mul_comm (k : ℚ)]

theorem w204162 {g r : ℕ} (a b : Fin (r ^ g * r ^ g)) :
    4 • (w837989 ((w899098 g r).symm b) - w837989 ((w899098 g r).symm a)) ∈ w829584 (Fin g) ↔ w716689 g r a b := by
  refine Iff.trans (b := (∀ i : Fin g, _) ∧ ∀ i : Fin g, _) (and_congr
    (forall_congr' fun i => (forall_prop_of_true trivial).trans
      (w904510 (((w899098 g r).symm b).1 i) (((w899098 g r).symm a).1 i)))
    (forall_congr' fun i => (forall_prop_of_true trivial).trans
      (w904510 (((w899098 g r).symm b).2 i) (((w899098 g r).symm a).2 i)))) ?_
  exact ⟨fun h i hi => ⟨h.1 ⟨i, List.mem_range.1 hi⟩, h.2 ⟨i, List.mem_range.1 hi⟩⟩,
    fun h => ⟨fun i => (h i (List.mem_range.2 i.2)).1, fun i => (h i (List.mem_range.2 i.2)).2⟩⟩

attribute [local irreducible] Computable

theorem w099507 : ComputablePred fun x : (ℕ × ℕ) × ℕ × ℕ => w716689 x.1.1 x.1.2 x.2.1 x.2.2 := by
  unfold w716689
  refine w686899.w409585 ?_ (by fun_prop)
  exact w686899.w912576 (w686899.w747957 (by fun_prop) (by fun_prop)) (w686899.w747957 (by fun_prop) (by fun_prop))

end w357067.K

end
