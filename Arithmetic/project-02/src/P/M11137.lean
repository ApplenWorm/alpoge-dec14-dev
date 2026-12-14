import P.M28530
import P.M37572

namespace w439130.E.v692232
open w439130 w439130.E.v798222

theorem w428726 (b : ℕ) : Computable (w734432 b) := by
  have w157548 : Computable fun l : ℕ => (l + b + 1) / 2 :=
    Primrec.nat_div.to_comp.comp (w947723 (w947723 Computable.id (w004186 b)) (w004186 1)) (w004186 2)
  exact (w179588 ℕ _ _ (v100079 (w004186 4) w157548) (w004186 1)).2.2.2.2

theorem w905403 : Computable w269027 := w040872 (w947723 Computable.id (w004186 1)) Computable.id

theorem w464455 : Computable w053105 := w428726 w932599

theorem w312762 : Computable w807173 := by
  have hm := w464455
  have h1 : Computable fun l => 2 * w053105 l := w040872 (w004186 2) hm
  have h2 : Computable fun l => 2 * (8 * (w053105 l + 1) ^ 2 * (l + (w929975 + 2))) :=
    w040872 (w004186 2) (w040872 (w040872 (w004186 8) (v100079 (w947723 hm (w004186 1)) (w004186 2))) (w947723 Computable.id (w004186 (w929975 + 2))))
  exact w229294 ℕ w269027 _ _ w905403 h1 h2

theorem w206743 (N : ℕ) : N ≤ w269027 N := Nat.le_mul_of_pos_left N (Nat.succ_pos N)

theorem w032754 (S N : ℕ) : N ≤ w038215 S N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    rw [w038215, Function.iterate_succ_apply]
    exact (w206743 N).trans (ih _)

theorem w868232 (S N : ℕ) : w038215 (S + 1) N = max N (w038215 S (w269027 N)) := by
  rw [max_eq_right ((w206743 N).trans (w032754 _ _)), w038215, w038215, Function.iterate_succ_apply]

end w439130.E.v692232
