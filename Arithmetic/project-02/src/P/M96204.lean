module

public import P.M01166

@[expose] public section

namespace w439130.w250134.v370472

theorem w561034 : w931175 := by
  intro p hp R _ a b
  have hsum : ∑ m ∈ Finset.Ioo 0 p, ((p.choose m / p : ℕ) : R) * a ^ m * b ^ (p - m) =
      ∑ m ∈ Finset.Ioo 0 p, a ^ m * b ^ (p - m) * ((p.choose m / p : ℕ) : R) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [v978183, hsum, add_pow_prime_eq' hp]
  ring

end w439130.w250134.v370472
