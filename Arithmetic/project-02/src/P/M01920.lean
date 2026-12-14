import P.M96812
import P.M72284
import P.M05004
import P.M39343
import P.M91406
import P.M57699
import P.M23900
import P.M38194
import P.M62615
import P.M72437
import P.M24831
import P.M63822
import P.M95483
import P.M53667
import P.M11845
import P.M60484
import P.M05000
import P.M93785
import P.M81782
import P.M46211
import P.M95111
import P.M79074
import P.M91594

noncomputable section

namespace w439130.w705092.w374723

open NumberField Height Module Polynomial w439130.V.w618655
open v746865

namespace w167948

theorem w668787 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : G b ≤ G^[99] b := by
  have w759487 : id ≤ G := fun x => by
    have h1 : x ≤ (x + 2) ^ (x + 2) :=
      le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by omega) _)
    exact le_trans h1 (hG.2 x)
  rw [Function.iterate_succ_apply']
  exact hG.1 (Function.id_le_iterate_of_id_le w759487 98 b)

theorem w622122 (f : ℤ[X]) (hdisc : f.discr ≠ 0) : w570589 f.discr ≤ w786390 f := by
  have w905096 : 1 ≤ w570589 f.discr := v746865.w504544 f.discr
  have w148728 : w570589 f.discr ≤ |(f.discr : ℝ)| := v746865.w033069 f.discr hdisc
  have w285351 : (1 : ℝ) ≤ |(f.discr : ℝ)| := by
    have : (1 : ℤ) ≤ |f.discr| := Int.one_le_abs hdisc
    exact_mod_cast this
  have w354342 : (0 : ℝ) ≤ 1 / ((f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1)) := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast h
      apply div_nonneg zero_le_one
      apply mul_nonneg (Nat.cast_nonneg _)
      linarith
  unfold w786390
  apply le_min w148728
  have := Real.one_le_rpow w285351 w354342
  nlinarith

end w167948

theorem w167948 : w916510 := by
  intro G G' hL hD g d w375690 f hm w795580 hdisc α hα β hβ
  have h1 := (hD g d w375690 f w795580 hdisc α hα β hβ).1
  rw [hm.leadingCoeff, one_mul] at h1
  set ε : ℝ := 1 / ((g : ℝ) + 1) with hε
  have hε0 : 0 ≤ ε := by positivity
  have w877478 := w167948.w622122 f hdisc
  have w905096 : 1 ≤ w570589 f.discr := v746865.w504544 f.discr
  have hdb : 0 < w786390 f := lt_of_lt_of_le (by linarith) w877478
  have w633919 : ((G g : ℕ) : ℝ) ≤ ((G' g : ℕ) : ℝ) := by
    exact_mod_cast le_trans (w167948.w668787 hL.1 g) (hL.2 g)
  calc ‖α - β‖ ≤ (G g : ℝ) * w786390 f * w570589 f.discr ^ ε := h1
    _ ≤ (G' g : ℝ) * w786390 f * w570589 f.discr ^ ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w633919 hdb.le)
          (Real.rpow_nonneg (by linarith) _)
    _ ≤ (G' g : ℝ) * w786390 f * w786390 f ^ ε := by
        gcongr
    _ = (G' g : ℝ) * w786390 f ^ (1 + ε) := by
        rw [Real.rpow_add hdb, Real.rpow_one, mul_assoc]

end w439130.w705092.w374723
