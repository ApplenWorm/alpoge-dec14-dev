module
public import P.M81656

@[expose] public section

namespace w439130.w409989

open w351061

namespace w750327

theorem w688113 (m : ℕ) : 0 < w856042 m :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

theorem w899986 (a b : ℕ) : w856042 (a * b) ≤ w856042 a * w856042 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Nat.le_mul_of_pos_right (w856042 0) (w688113 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa using Nat.le_mul_of_pos_left (w856042 0) (w688113 a)
  unfold w856042
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ hp =>
    Nat.pos_of_mem_primeFactors (Finset.mem_inter.mp hp).1)

end w750327

theorem w287338 : w750327 := by
  intro s f
  induction s using Finset.induction_on with
  | empty => simp [w856042]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (w750327.w899986 _ _).trans (Nat.mul_le_mul_left _ ih)

end w439130.w409989
