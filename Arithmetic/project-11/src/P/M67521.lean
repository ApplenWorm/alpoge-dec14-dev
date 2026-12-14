import P.M12104
import P.M65033
import P.M34102
import P.M86432
import P.M88122

open scoped NNReal
noncomputable section
namespace w403962.w620020
open w357961 w357961.v746865 w903466

private theorem w193191 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem w647144 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem w426955 {A : v746865} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [w075803.w875043.w155623]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

private theorem w566452 {A : v746865} {y : A.M.F} {R : ℕ}
    (hy : w904492.w327685 y R) (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  set z := w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y
  set N := R + L + a.natAbs
  have hN : (N : ℤ) = R + L + |a| := by simp only [N, Nat.cast_add, Int.natCast_natAbs]
  have ha := abs_nonneg a
  have w789970 := neg_abs_le a
  have hau := le_abs_self a
  rw [(hy.v558824 (by omega : R ≤ N)).w266065 χ h₀ h₁,
    ((w075803.w875043.w985608 a L hy).v558824 (by omega : R + L ≤ N)).w266065 χ h₀ h₁, hN]
  set M : ℤ := R + L + |a|
  have high : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℝ) < j := by exact_mod_cast (show (R : ℤ) < j by grind)
      rw [hy.w694196.high _ hj, h₀]
  have below : ∑ i ∈ Finset.Ioc (-M) a, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by simp [z, w426955, (Finset.mem_Ioc.1 hi).2]
  have above : ∑ i ∈ Finset.Ioc a M, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by
      simp [z, w426955, not_le.2 (Finset.mem_Ioc.1 hi).1]
  have := w647144 (fun j => χ (y.step (j : ℝ))) a M L
  have := w193191 (fun i => χ (y.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  have := w193191 (fun i => χ (y.step (i : ℝ))) (by omega : a ≤ a + L)
    (by omega : a + L ≤ M)
  have := w193191 (fun i => χ (y.step (i : ℝ))) (by omega : a + L ≤ M)
    (by omega : M ≤ M + L)
  have := w193191 (fun i => χ (z.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  linarith

private theorem w046888 {A : v746865} (a c : ℝ) (k : ℝ≥0) :
    w075803.w875043.w433116 a k (w560912.const c : A.M.F) = w560912.const (max (min c a) (c - k)) := by
  ext1
  funext t
  simp only [w075803.w875043.w155623, w560912.w683294]
  have hk : (0 : ℝ) ≤ k := k.coe_nonneg
  split_ifs <;> grind

theorem w299195 : w632844 := by
  intro A d q n y R L a hn hfin w833458 hL
  have w785894 := w566452 w833458 a L d.deg d.w978364 d.w379882
  have w887598 := w566452 w833458 a L (fun S => A.w689796 q S n)
    (w740316 q n) (w349116 q hn)
  set z := w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y
  have hz : A.w152852 z := hfin.w432564 w075803.w875043.w269342
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.mass
  have w599225 : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨hz, w075803.w875043.w985608 a L w833458, ?_, ?_, fun P => ?_, ?_⟩
  · simp only [v622112.D]
    linarith
  · have center : dist y (w560912.const (w560912.v463997 y)) = w225675 y.w219048 := by
      have e := w560912.w663079 hm y (w560912.v463997 y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (w603083 _) two_ne_zero).1 e
    calc w225675 z.w219048
        ≤ dist z (w560912.const (max (min (w560912.v463997 y) (a : ℝ)) (w560912.v463997 y - (L : ℝ≥0)))) :=
          w560912.w026391 hm _ _
      _ = dist z (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) (w560912.const (w560912.v463997 y) : A.M.F)) := by
          rw [w046888]
      _ ≤ dist y (w560912.const (w560912.v463997 y)) := w075803.w875043.w605761 _ _
      _ = w225675 y.w219048 := center
  · ext1
    funext c
    rw [v746865.w345391, w075803.w875043.w155623, w075803.w875043.w155623]
    split_ifs <;> rfl
  · obtain ⟨c, hc, w814347⟩ := (Finset.Ioc a (a + L)).exists_max_image
      (fun j : ℤ => w653858 d q n (y.step (j : ℝ))) ⟨a + L, by simp [hL]⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have total := Finset.sum_le_card_nsmul _ _ _ w814347
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at total
    simp only [w653858, Finset.sum_add_distrib, ← Finset.mul_sum] at total
    simp only [w680012, w653858, v622112.D]
    rw [w378804 q hz.1 hn, w378804 q hfin.1 hn, w887598, mul_add]
    linarith

end w403962.w620020
