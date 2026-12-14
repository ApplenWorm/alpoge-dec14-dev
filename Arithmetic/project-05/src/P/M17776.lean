module
public import P.M18976

public section

namespace w439130.w409989.w451509

open w351061 w387988 Polynomial w439130.w409989

namespace w144147

private theorem w692742 {x : ℝ} (hx : 0 < x) (d : ℕ) (ε : ℝ) :
    x ^ d = x ^ ((d : ℝ) - 1 - ε) * x ^ (1 + ε) := by
  rw [← Real.rpow_add hx, ← Real.rpow_natCast]
  congr 1
  ring

end w144147

open w144147 in
theorem w761996 : w144147 := by
  intro w489504 w606282 R w133031 f hsep hd H hH S j m hm hfm
  set P : ℝ := ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) with hP
  set k : ℕ := (f.eval m).natAbs with hk
  set x : ℝ := |(m : ℝ)|
  set δ : ℝ := 1 / ((j : ℝ) + 1)
  have w306636 : 0 < k := Int.natAbs_pos.mpr hfm
  have hx : 0 < x := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  have w942730 : (k : ℝ) = |((f.eval m : ℤ) : ℝ)| := by
    rw [hk, Nat.cast_natAbs, Int.cast_abs]
  have hmul : (w723038 S k : ℝ) * (w856042 k : ℝ) ≤
      P * (((f.natDegree + 1) * H : ℕ) * x ^ f.natDegree) := by
    have h1 : ((w856042 k * w723038 S k : ℕ) : ℝ) ≤ ((∏ p ∈ S with p.Prime, p) * k : ℕ) :=
      Nat.cast_le.mpr (w489504 S k w306636)
    rw [mul_comm]
    calc (w856042 k : ℝ) * w723038 S k ≤ P * k := by rw [hP]; exact_mod_cast h1
      _ ≤ P * (((f.natDegree + 1) * H : ℕ) * x ^      f.natDegree) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [w942730]; exact w606282 f H hH m hm
  have hb : 0 < x ^ ((f.natDegree : ℝ) - 1 - δ) := Real.rpow_pos_of_pos hx _
  have hRb := w133031 f hsep hd H hH j m hm hfm
  have hs : (0 : ℝ) ≤ w723038 S k := by positivity
  have key : (w723038 S k : ℝ) * x ^ ((f.natDegree : ℝ) - 1 - δ) ≤
      (P * (w759905 R f.natDegree H j : ℕ) * x ^ (1 + δ)) *
        x ^ ((f.natDegree : ℝ) - 1 - δ) := by
    calc (w723038 S k : ℝ) * x ^ ((f.natDegree : ℝ) - 1 - δ)
        ≤ (w723038 S k : ℝ) * ((R f.natDegree H j : ℝ) * (w856042 k : ℝ)) :=
          mul_le_mul_of_nonneg_left hRb hs
      _ = (R f.natDegree H j : ℝ) * ((w723038 S k : ℝ) * (w856042 k : ℝ)) := by ring
      _ ≤ (R f.natDegree H j : ℝ) * (P * (((f.natDegree + 1) * H : ℕ) * x ^ f.natDegree)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (P * (w759905 R f.natDegree H j : ℕ) * x ^ (1 + δ)) *
            x ^ ((f.natDegree : ℝ) - 1 - δ) := by
          rw [w692742 hx f.natDegree δ, w759905]
          push_cast
          ring
  exact le_of_mul_le_mul_right key hb

end w439130.w409989.w451509
