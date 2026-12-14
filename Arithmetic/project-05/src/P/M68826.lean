module
public import P.M04600

@[expose] public section

namespace w439130.w409989.w451509

private theorem w157017 (z n : ℕ) :
    w890740 z (n + z.factorial ^ 2) ↔ w890740 z n := by
  unfold w890740
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpz => ?_
  have h : p ^ 2 ∣ z.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpz) 2
  rw [Nat.dvd_add_left h]

theorem w268471 : w561676 := by
  intro z g m
  have e : ∀ i, m + z.factorial ^ 2 + i = m + i + z.factorial ^ 2 := fun i => by ring
  simp only [w543644, e, w157017]

end w439130.w409989.w451509
