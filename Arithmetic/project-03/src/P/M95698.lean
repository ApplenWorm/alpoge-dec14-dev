module
public import P.M61493

@[expose] public section

namespace w439130.v447140

theorem w845451 {l : ℕ} (hl : l.Prime) {z : ℤ} (hz : z ≠ 0) :
    Real.log ((padicNorm l (z : ℚ) : ℚ) : ℝ) = -((z.natAbs.factorization l : ℕ) : ℝ) * Real.log l := by
  have hz' : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  rw [padicNorm.eq_zpow_of_nonzero hz', padicValRat.of_int, padicValInt, ← Nat.factorization_def _ hl,
    Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow]
  push_cast
  ring

theorem w850690 (S : Finset ℕ) (n : ℕ) :
    Real.log n = ∑ l ∈ n.primeFactors \ S, (n.factorization l : ℝ) * Real.log l +
      ∑ l ∈ S, (n.factorization l : ℝ) * Real.log l := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    ← Finset.sum_filter_add_sum_filter_not n.primeFactors (· ∉ S), Finset.sdiff_eq_filter]
  congr 1
  refine Finset.sum_subset (fun l hl => by simpa using (Finset.mem_filter.1 hl).2) ?_
  intro l _ hl
  have hnot : l ∉ n.primeFactors := fun h => hl (Finset.mem_filter.2 ⟨h, by simpa⟩)
  have h0 : n.factorization l = 0 := by
    by_contra h
    exact hnot (Nat.support_factorization n ▸ Finsupp.mem_support_iff.2 h)
  simp [h0]

theorem w629130 : w508174 := by
  intro S hS m x y hm hx hy
  have hx' : (x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx
  have hy' : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  have hpos : ∀ l ∈ S, (0 : ℝ) < ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) := fun l hl => by
    haveI := Fact.mk (hS l hl)
    exact_mod_cast mul_pos ((padicNorm.nonneg _).lt_of_ne (padicNorm.nonzero hx').symm)
      ((padicNorm.nonneg _).lt_of_ne (padicNorm.nonzero hy').symm)
  have w011886 : Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) =
      -(∑ l ∈ S, (x.natAbs.factorization l : ℝ) * Real.log l) -
        ∑ l ∈ S, (y.natAbs.factorization l : ℝ) * Real.log l := by
    rw [Real.log_prod (fun l hl => (hpos l hl).ne'), ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    haveI := Fact.mk (hS l hl)
    rw [Rat.cast_mul, Real.log_mul (by exact_mod_cast padicNorm.nonzero hx')
      (by exact_mod_cast padicNorm.nonzero hy'), w845451 (hS l hl) hx,
      w845451 (hS l hl) hy]
    ring
  have habs : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by rw [Nat.cast_natAbs, Int.cast_abs]
  have hoff : ∀ z : ℤ, 0 ≤ w832505 S z := fun z =>
    Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg l)
  have hsplit : ∀ z : ℤ, Real.log (z.natAbs : ℝ) =
      w832505 S z + ∑ l ∈ S, (z.natAbs.factorization l : ℝ) * Real.log l := fun z =>
    w850690 S z.natAbs
  have hm0 : (m.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm)
  have hx0 : (x.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hx)
  have hy0 : (y.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hy)
  refine ⟨?_, ?_⟩
  · have hF : ∀ l, (m * x * y).natAbs.factorization l =
        m.natAbs.factorization l + x.natAbs.factorization l + y.natAbs.factorization l := fun l => by
      rw [Int.natAbs_mul, Int.natAbs_mul,
        Nat.factorization_mul (mul_ne_zero (Int.natAbs_ne_zero.mpr hm) (Int.natAbs_ne_zero.mpr hx))
          (Int.natAbs_ne_zero.mpr hy),
        Nat.factorization_mul (Int.natAbs_ne_zero.mpr hm) (Int.natAbs_ne_zero.mpr hx)]
      rfl
    have hle : ∑ l ∈ S, (x.natAbs.factorization l : ℝ) * Real.log l +
        ∑ l ∈ S, (y.natAbs.factorization l : ℝ) * Real.log l ≤
          ∑ l ∈ S, ((m * x * y).natAbs.factorization l : ℝ) * Real.log l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) (m.natAbs.factorization l)) (Real.log_natCast_nonneg l)
      rw [hF l]
      push_cast
      nlinarith
    have hN : Real.log ((m * x * y).natAbs : ℝ) =
        Real.log (m.natAbs : ℝ) + Real.log (x.natAbs : ℝ) + Real.log (y.natAbs : ℝ) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_ne_zero hm0 hx0) hy0,
        Real.log_mul hm0 hx0]
    rw [habs m, habs x, habs y, w011886]
    linarith [hsplit (m * x * y)]
  · have hxr : (0 : ℝ) < |(x : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx)
    have hyr : (0 : ℝ) < |(y : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hy)
    rw [← Real.log_le_log_iff (one_div_pos.mpr (mul_pos hxr hyr)) (Finset.prod_pos hpos), w011886, one_div,
      Real.log_inv, Real.log_mul hxr.ne' hyr.ne', habs x, habs y]
    linarith [hsplit x, hsplit y, hoff x, hoff y]

end w439130.v447140
