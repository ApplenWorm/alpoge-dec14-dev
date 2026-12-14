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

namespace w186350

theorem w064549 (d : ℕ) : (d : ℝ) + 1 ≤ w778835 d := by
  unfold w778835
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h2 : 2 ^ d ≤ 2 ^ (d + 2) ^ 3 := Nat.pow_le_pow_right (by norm_num)
    ((Nat.le_add_right d 2).trans (Nat.le_self_pow (by norm_num) _))
  exact_mod_cast h1.trans h2

theorem w755441 (d : ℕ) : w150804 d ≤ (2 : ℝ) ^ (2 * d ^ 2) := by
  unfold w150804
  have h : ∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ) ≤ ∏ _i : Fin d, (2 : ℝ) ^ d := by
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (by norm_num) (by simp only [Fin.card_Ioi]; omega)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at h
  calc (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (d * d)) ^ 2 := by
        gcongr
    _ = (2 : ℝ) ^ (2 * d ^ 2) := by rw [← pow_mul]; congr 1; ring

theorem w845699 (d : ℕ) :
    w150804 d * ((d : ℝ) + 1) ^ (2 * d - 2) ≤ w778835 d := by
  have hK := w755441 d
  have h1 : (d : ℝ) + 1 ≤ 2 ^ d := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    exact_mod_cast this
  have hle : d * (2 * d - 2) ≤ 2 * d ^ 2 :=
    (Nat.mul_le_mul_left d (Nat.sub_le _ _)).trans (le_of_eq (by ring))
  have h2 : ((d : ℝ) + 1) ^ (2 * d - 2) ≤ (2 : ℝ) ^ (2 * d ^ 2) := by
    calc ((d : ℝ) + 1) ^ (2 * d - 2) ≤ ((2 : ℝ) ^ d) ^ (2 * d - 2) := by gcongr
      _ = (2 : ℝ) ^ (d * (2 * d - 2)) := by rw [pow_mul]
      _ ≤ (2 : ℝ) ^ (2 * d ^ 2) := pow_le_pow_right₀ (by norm_num) hle
  have h4 : 4 * d ^ 2 ≤ (d + 2) ^ 3 := by nlinarith [Nat.zero_le d, Nat.zero_le (d * d * d)]
  unfold w778835
  calc w150804 d * ((d : ℝ) + 1) ^ (2 * d - 2)
      ≤ (2 : ℝ) ^ (2 * d ^ 2) * (2 : ℝ) ^ (2 * d ^ 2) :=
        mul_le_mul hK h2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (4 * d ^ 2) := by rw [← pow_add]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (d + 2) ^ 3 := pow_le_pow_right₀ (by norm_num) h4

end w186350

theorem w186350 : w771819 := by
  intro d f hf hd
  have hs1 := w003818 f hf
  have hs0 : 0 ≤ size f := by linarith
  have hmm := w292314 f d hd
  have w171211 : (f.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ w778835 d * size f :=
    hmm.trans (mul_le_mul_of_nonneg_right (w186350.w064549 d) hs0)
  refine ⟨?_, fun z hz => (w280479 f hf z hz).trans w171211,
    fun α hα => ?_, fun x y => ?_⟩
  · obtain ⟨α, hα⟩ := w025056 f
    have key := w203548 w395032 f hf α hα
    rw [← w683704 f α hα, hd] at key
    have hm0 : 0 ≤ (f.map (algebraMap ℤ ℂ)).mahlerMeasure := mahlerMeasure_nonneg _
    have hK : 0 ≤ w150804 d := by unfold w150804; positivity
    have hp : (0 : ℝ) ≤ size f ^ (2 * d - 2) := by positivity
    calc |(f.discr : ℝ)| ≤ w150804 d *
          (f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (2 * d - 2) := key
      _ ≤ w150804 d * (((d : ℝ) + 1) * size f) ^ (2 * d - 2) := by gcongr
      _ = w150804 d * ((d : ℝ) + 1) ^ (2 * d - 2) * size f ^ (2 * d - 2) := by
          rw [mul_pow]; ring
      _ ≤ w778835 d * size f ^ (2 * d - 2) :=
          mul_le_mul_of_nonneg_right (w186350.w845699 d) hp
  · rw [← w683704 f α hα]
    exact w171211
  · refine (w546956 f d x y).trans ?_
    have hm : 0 ≤ max |(x : ℝ)| |(y : ℝ)| ^ d := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (w186350.w064549 d) hs0) hm

end w439130.w705092.w374723
