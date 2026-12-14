import P.M21912

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w461137
open w357961 w903466 w439130.w906888.w682013

private theorem w193191 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem w647144 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem w426955 {A : v166225} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [w075803.w875043.w155623]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem w405597 : w940996 := by
  intro A y R hy a L χ h₀ h₁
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

end w439130.w906888.v602443.w461137

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w595172

theorem w191997 (A : v166225) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.w640768 ℓ S T) : 0 ≤ A.B.w628717 q S T := by
  have h' : Real.log q * A.B.w640768 q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.w640768 ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold w585747.w628717 w585747.v759745
  linarith

end w595172

theorem w957322 (deg : w461137.w230433) (summable : w461137.w497794)
    (w862222 : w461137.w760073) : w919065 := by
  intro A q n S T hS hT
  refine ⟨w595172.w191997 A q (summable A S T hS hT), ?_⟩
  have w795580 := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (w862222 A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold v166225.w389865 w585747.w628717
  linarith [hb, w795580]

end w439130.w906888.v602443

end

end
