module
public import P.M74803
public import P.M72467

@[expose] public section

namespace w387988

noncomputable def w091525 {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : RatFunc L :=
  w767112 A B * w719564 (w685134 A B p x) ^ 2 -
    (w685134 A B p x ^ 3 + RatFunc.C (w566442 A p x) * w685134 A B p x +
      RatFunc.C (w158316 A B p x))

theorem w276481 {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) :
    w772445 A B p x ↔ w091525 A B p x = 0 := by
  rw [w091525, sub_eq_zero]
  rfl

theorem w497397 {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) :
    w719564 (w685134 A B p x) = 1 + ∑ k ∈ Finset.Ico 1 p,
      (-RatFunc.C (3 * x k ^ 2 + A) / (RatFunc.X - RatFunc.C (x k)) ^ 2 -
        4 * RatFunc.C (x k ^ 3 + A * x k + B) / (RatFunc.X - RatFunc.C (x k)) ^ 3) := by
  rw [w685134, w499109, w796087, w001281]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : (RatFunc.X - RatFunc.C (x k) : RatFunc L) ≠ 0 := by
    have h := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (x k))
    simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h
  have h2 : (2 : RatFunc L) * RatFunc.C (x k ^ 3 + A * x k + B) =
      RatFunc.C (2 * (x k ^ 3 + A * x k + B)) := by
    rw [map_mul]
    congr 1
    exact (map_ofNat RatFunc.C 2).symm
  have hd : w719564 (RatFunc.X - RatFunc.C (x k) : RatFunc L) = 1 := by
    rw [w350327, w796087, w176330, sub_zero]
  rw [w499109, w264580 _ _ hs, h2, w264580 _ _ (pow_ne_zero 2 hs),
    w176330, w176330, w486848, hd]
  field_simp
  simp only [map_mul, map_ofNat]
  ring

end w387988
