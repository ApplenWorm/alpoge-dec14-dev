import Mathlib
import P.M33870
import P.M20871
import P.M51919

namespace v648205.w538264.w107924.w568910

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem w710736 {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 0 < n) {z : R}
    (hz : IsPrimitiveRoot z n) :
    (∀ x : R, ∏ j ∈ Finset.range n, (x - z ^ j) = x ^ n - 1) ∧
      ∀ j < n, ∏ i ∈ (Finset.range n).erase j, (z ^ j - z ^ i) = (n : R) * z ^ (j * (n - 1)) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have w724196 : ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (z ^ j)) =
      (Polynomial.X ^ n - 1 : Polynomial R) := by
    rw [Polynomial.X_pow_sub_one_eq_prod hn hz]
    have w102701 : Polynomial.nthRootsFinset n (1 : R) = (Finset.range n).image (fun j => z ^ j) := by
      ext x
      rw [Polynomial.mem_nthRootsFinset hn, Finset.mem_image]
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := hz.eq_pow_of_pow_eq_one hx
        exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
      · rintro ⟨i, -, rfl⟩
        rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    rw [w102701, Finset.prod_image]
    intro a ha b hb hab
    exact hz.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  refine ⟨fun x => ?_, fun j hj => ?_⟩
  · have := congrArg (Polynomial.eval x) w724196
    simpa [Polynomial.eval_prod] using this
  · have hmem : j ∈ Finset.range n := Finset.mem_range.mpr hj
    rw [← Finset.mul_prod_erase _ _ hmem] at w724196
    have hd := congrArg (fun p => Polynomial.eval (z ^ j) (Polynomial.derivative p)) w724196
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
      Polynomial.derivative_X_pow, Polynomial.derivative_one, Polynomial.eval_pow,
      Polynomial.eval_natCast, Polynomial.eval_prod] at hd
    rw [hd, ← pow_mul]

end

end v648205.w538264.w107924.w568910
