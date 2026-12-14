import P.M45441
import P.M86432
import P.M36161
import P.M39212
import P.M54562
import P.M35098
import P.M24585

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w403962.w233010.w619976
open w357961
open w903466 v767560
namespace v622112
open w357961.v622112
open v746865
variable {A : v746865} (d : v622112 A) {y z : A.M.F} {δ R : ℝ}
theorem _root_.w403962.w233010.w619976.w702102 {C : ℝ} (hC : (3 + 4 *
    √w157601) * Real.pi ≤ C) :
    d.w461594 C := by
  intro x δ θ hδ a hx
  have fin : A.w152852 (((A.F x).v189190 δ θ hδ).v311397 a) := by
    refine ⟨w560912.w884666 _ θ hδ a, fun b => ?_⟩
    rw [w560912.w664324]
    split_ifs
    exacts [w515103, w819018 ⟨x, _, hx, rfl⟩, w870049]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.v466085 hδ
  have bound : ∀ b, -d.deg ((((A.F x).v189190 δ θ hδ).v311397 a).step b) ≤
      (3 + 4 * √w157601) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [w560912.w664324]
    split_ifs
    · rw [d.w379882, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.tow058570.w818045 hx]
      refine w696420 x.v466085 hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.w978364, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.w788067 fin).neg
      ((w042757 hs).const_mul _) bound
  rw [integral_const_mul, w080894 hs] at le
  rw [D, ← integral_neg, (A.tow058570.w292090 hx).2]
  exact le.trans (by nlinarith)
theorem _root_.w403962.w233010.w619976.w540784 {C : ℝ} (hC : 96 ≤
    C) : d.w292158 C := by
  intro y z δ R hδ hR w971534 w001209 hy hz
  have h := d.w602736 hδ hR w971534 w001209 hy hz d.deg d.w978364 d.w379882 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.v281426 hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [w354763, D]
  linarith

end v622112
namespace v622112
open w357961.v622112
open v746865
variable {A : v746865} (d : v622112 A)

private theorem w711980 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem _root_.w403962.w233010.w619976.w590794 {C : ℝ} (hC : 90 ≤
    C) : d.w234850 C := by
  intro k E ν e he
  linarith [w982506.w833699 E d ν he, w711980 hC E.H e]

private theorem w289911 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : w494126 A k) (hR : 1 ≤ E.w492462) {e : ℕ}
    (he : e ≤ 2 * E.w492462 + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.w884184 P (w982506.v924429 E e) (w982506.v073241 E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) := by
  have law := w982506.w375583 E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (w797744 E.tov999155 E.fin e), w711980 hC E.H E.w492462]

theorem _root_.w403962.w233010.w619976.w677537 {C : ℝ} (hC : 90 ≤
    C) : d.w755707 C := by
  intro k E e he hR
  refine ⟨?_, fun P => A.w884184 P (w982506.v924429 E e) (w982506.v073241 E e),
      fun _ => ENNReal.toReal_nonneg,
    (w289911 d) hC E hR he, fun P E' h => w982506.w813951 E d h e⟩
  have law := w982506.w375583 E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [w711980 hC E.H E.w492462]

theorem _root_.w403962.w233010.w619976.w848080 {C : ℝ} (hC : 90 ≤ C) :
    d.w908431 C := by
  intro k E
  refine ⟨w982506.w336717 E, w982506.w810437 E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => w982506.w877675 E h hp hp',
        fun p hp => w982506.w284318 E h hp⟩⟩
  have w038678 := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (w982506.w099896 E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at w038678
  rw [Finset.sum_comm] at w038678
  refine w038678.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      (w289911 d) hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end v622112
end w403962.w233010.w619976
