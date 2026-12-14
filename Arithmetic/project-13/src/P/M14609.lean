import P.M21912
import P.M65033
import P.M88122

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w867879

theorem w740316 (A : v166225) (q : Nat.Primes) (n : A.X q) : A.B.w689796 q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [w585747.w689796, A.B.w922226, (A.v132842 q).w422231, v556251.w753899 n.pt.2]

theorem w349116 (A : v166225) (q : Nat.Primes) {n : A.X q} (hn : (A.v132842 q).w907786 n = 0) :
    A.B.w689796 q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := v556251.w034898 (ι := Unit) n.pt.2
  rw [v556251.w972527] at top
  rw [w585747.w689796, A.B.w922226, (A.v132842 q).w557385, top]
  exact mul_eq_zero_of_right _ hn

theorem w378804 (A : v166225) (q : Nat.Primes) {y : A.M.F} (hy : (Set.range y.step).Finite)
    {n : A.X q}
    (hn : (A.v132842 q).w907786 n = 0) : (A.v132842 q).b y n = ∫ c, A.B.w689796 q (y.step c) n := by
  simp only [(A.v132842 q).w832949 y hy n hn, w585747.w689796, A.B.w922226]

theorem w046888 (A : v166225) (a c : ℝ) (k : ℝ≥0) :
    w075803.w875043.w433116 a k (w560912.const c : A.M.F) = w560912.const (max (min c a) (c + -(k : ℝ))) := by
  ext1
  funext t
  rw [w075803.w875043.w155623, w560912.w683294, w560912.w683294, w560912.w683294]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [ite_eq_left ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [ite_eq_right (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem w558578 (A : v166225) (a : ℝ) (k : ℝ≥0) (y : A.M.F) :
    w225675 (w075803.w875043.w433116 a k y).w219048 ≤ w225675 y.w219048 := by
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
  have center : dist y (w560912.const (w560912.v463997 y)) = w225675 y.w219048 := by
    have e := w560912.w663079 hm y (w560912.v463997 y)
    rw [sub_self, zero_pow two_ne_zero, add_zero] at e
    exact (pow_left_inj₀ dist_nonneg (w603083 _) two_ne_zero).1 e
  calc w225675 (w075803.w875043.w433116 a k y).w219048
      ≤ dist (w075803.w875043.w433116 a k y) (w560912.const
          (max (min (w560912.v463997 y) a) (w560912.v463997 y + -(k : ℝ)))) :=
        w560912.w026391 hm _ _
    _ = dist (w075803.w875043.w433116 a k y) (w075803.w875043.w433116 a k (w560912.const (w560912.v463997 y) : A.M.F)) := by
        rw [w046888]
    _ ≤ dist y (w560912.const (w560912.v463997 y)) := w075803.w875043.w605761 _ _
    _ = w225675 y.w219048 := center

end w867879

open w867879 in
theorem w261538 (split : w461137.w940996) : w367644 := by
  intro A q n y R L a hn hfin w833458 hL
  have w039743 : A.w152852 (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) :=
      hfin.w432564 w075803.w875043.w269342
  have w785894 := split A y R w833458 a L (fun S => A.v957260 S) A.w978364 A.w379882
  have w887598 := split A y R w833458 a L (fun S => A.B.w689796 q S n) (w740316 A q n) (w349116 A q hn)
  have w876806 : ∑ i ∈ Finset.Ioc a (a + L), A.v957260 (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => A.w142242 (hfin.2 _)
  refine ⟨⟨w039743, w075803.w875043.w985608 a L w833458, ?_⟩, w558578 A _ _ y, ?_, ?_⟩
  · simp only [v166225.D]
    linarith
  · intro P
    ext1
    funext c
    rw [v166225.w345391, w075803.w875043.w155623, w075803.w875043.w155623]
    split_ifs <;> rfl
  · obtain ⟨l, hl, w814347⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => A.w389865 q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨l, (Finset.mem_Ioc.1 hl).1, (Finset.mem_Ioc.1 hl).2, ?_⟩
    have w706809 := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => A.w389865 q n (y.step (j : ℝ))) _ w814347
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at w706809
    have expand : ∑ i ∈ Finset.Ioc a (a + L), A.w389865 q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), A.v957260 (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.w689796 q (y.step (i : ℝ)) n := by
      simp only [v166225.w389865, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.B.w689796 q (y.step c) n) =
        Real.log q * (∫ c, A.B.w689796 q ((w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.w689796 q (y.step (i : ℝ)) n := by
      rw [w887598, mul_add]
    simp only [v166225.w781854, v166225.D]
    rw [w378804 A q w039743.1 hn, w378804 A q hfin.1 hn]
    linarith

end w439130.w906888.v602443
