import P.M27980
import P.M65033
import P.M34102
import P.M86432
import P.M88122

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v307400
open w357961 w357961.v746865 w903466

theorem w193191 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

theorem w647144 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

theorem w426955 {A : v746865} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [w075803.w875043.w155623]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem w566452 {A : v746865} {y : A.M.F} {R : ℕ} (hy : w904492.w327685 y R)
    (a : ℤ) (L : ℕ)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  have w167360 : w904492.w327685 y (R + L + a.natAbs) := hy.v558824 (by omega)
  have hrM : w904492.w327685 (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (w075803.w875043.w985608 a L hy).v558824 (by omega)
  have hyI := w167360.w266065 χ h₀ h₁
  have w059618 : ∫ c, χ ((w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.w266065 χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by
    simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI w059618
  have w221876 : (0 : ℤ) ≤ R := Nat.cast_nonneg R
  have w262360 : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high w253493
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.w694196.high _ hj', h₀]
    have hyS := w193191 (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have w682267 := w193191 (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have w121262 := w193191 (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := w193191 (fun i =>
        χ ((w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have w800729 := w647144 (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [w426955, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [w426955, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
        χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
            (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L),
        χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) w059618).symm

theorem w046888 {A : v746865} (a c : ℝ) (k : ℝ≥0) :
    w075803.w875043.w433116 a k (w560912.const c : A.M.F) = w560912.const (max (min c a) (c + -(k : ℝ))) := by
  ext1
  funext t
  rw [w075803.w875043.w155623, w560912.w683294, w560912.w683294, w560912.w683294]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [if_pos ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [if_neg (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem w237968 : v206540 := by
  intro A d q n y R L a hn hfin w833458 hL
  have w039743 : A.w152852 (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) :=
      hfin.w432564 w075803.w875043.w269342
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.mass
  have w785894 := w566452 w833458 a L (fun S => d.deg S) d.w978364 d.w379882
  have w887598 := w566452 w833458 a L (fun S => A.w689796 q S n) (w740316 q n)
      (w349116 q hn)
  have w876806 : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨w039743, w075803.w875043.w985608 a L w833458, ?_, ?_, ?_, ?_⟩
  · simp only [v622112.D]
    linarith
  · have center : dist y (w560912.const (w560912.v463997 y)) = w225675 y.w219048 := by
      have e := w560912.w663079 hm y (w560912.v463997 y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (w603083 _) two_ne_zero).1 e
    calc w225675 (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).w219048
        ≤ dist (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y)
            (w560912.const (max (min (w560912.v463997 y) (a : ℝ)) (w560912.v463997 y + -((L : ℝ≥0) : ℝ)))) :=
          w560912.w026391 hm _ _
      _ = dist (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y)
            (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) (w560912.const (w560912.v463997 y) : A.M.F)) := by
              rw [w046888]
      _ ≤ dist y (w560912.const (w560912.v463997 y)) := w075803.w875043.w605761 _ _
      _ = w225675 y.w219048 := center
  · intro P
    ext1
    funext c
    rw [v746865.w345391, w075803.w875043.w155623, w075803.w875043.w155623]
    split_ifs <;> rfl
  · obtain ⟨c, hc, w814347⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => w389865 d q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have w706809 := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => w389865 d q n (y.step (j : ℝ))) _ w814347
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at w706809
    have expand : ∑ i ∈ Finset.Ioc a (a + L), w389865 d q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.w689796 q (y.step (i : ℝ)) n := by
      simp only [w389865, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.w689796 q (y.step c) n) =
        Real.log q * (∫ c, A.w689796 q ((w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.w689796 q (y.step (i : ℝ)) n := by
      rw [w887598, mul_add]
    simp only [w781854, v622112.D]
    rw [w378804 q w039743.1 hn, w378804 q hfin.1 hn]
    linarith

end w439130.E.v307400
