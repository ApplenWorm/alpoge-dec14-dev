module
public import P.M85616
public import P.M76754

public section

namespace w439130.w611278.w960669

open Matrix w439130.v587466 w141474 w308576

public theorem w294240 : w681029 := by
  intro R K _ _ _ g F B _ _ _ π hg I
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨v, w573381⟩ := π.w401934
  have hX : (Matrix.of fun i a => w476194 π id (I i) a) =
      (Matrix.of fun b i => π.w382116.minor (Function.update π.base b (I i))).transpose *
        Matrix.diagonal fun a => Ring.inverse (π.v668546 a) := by
    ext i a
    simp [w476194, Matrix.mul_diagonal, π.w414413]
  have w759487 := (w633892 _ _ _ _ _ _ π.w382116 π.injective).2.2.2 I π.base
  rw [← w573381] at w759487
  have hw : ∏ a, Ring.inverse (π.v668546 a) = (↑v⁻¹ : B) ^ n := by
    rw [Fin.prod_univ_succ]
    simp [w689945.v668546, w678951, ← w573381, Ring.inverse_unit]
  rw [hX, det_mul, det_transpose, det_diagonal, hw, ← π.w414413]
  have hC : (Matrix.of fun b i => π.w382116.minor (Function.update π.base b (I i))).det =
      (v : B) ^ n * π.w382116.minor I := by
    rw [← v.isUnit.mul_left_inj, w759487]
    ring
  rw [hC, mul_right_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul]

end w439130.w611278.w960669
