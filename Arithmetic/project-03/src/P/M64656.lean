module
public import P.M04309

@[expose] public section

namespace w439130.v447140

theorem w536956 {M l : ℕ} (hl : l ∈ M.primeFactors) :
    1 ≤ M.factorization l :=
  Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))

theorem w922655 {S : Finset ℕ} {g : ℕ → ℕ} (hS : ∀ q ∈ S, q.Prime)
    (hg : ∀ q ∈ S, g q ≠ 0) (l : ℕ) : l ∈ (∏ q ∈ S, q ^ g q).primeFactors ↔ l ∈ S := by
  have w713276 : ∏ q ∈ S, q ^ g q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hS q hq).ne_zero
  rw [Nat.mem_primeFactors_of_ne_zero w713276]
  constructor
  · rintro ⟨hl, hdvd⟩
    obtain ⟨q, hq, hlq⟩ := (Prime.dvd_finsetProd_iff hl.prime (fun q => q ^ g q)).mp hdvd
    have w226118 : l = q := (Nat.prime_dvd_prime_iff_eq hl (hS q hq)).mp (hl.dvd_of_dvd_pow hlq)
    exact w226118 ▸ hq
  · intro hl
    exact ⟨hS l hl, dvd_trans (dvd_pow_self l (hg l hl)) (Finset.dvd_prod_of_mem (fun q => q ^ g q) hl)⟩

theorem w013653 {s : Finset ℕ} (hs : ∀ l ∈ s, l ≠ 0) (g : ℕ → ℕ) :
    Real.log ((∏ l ∈ s, l ^ g l : ℕ) : ℝ) = ∑ l ∈ s, (g l : ℝ) * Real.log l := by
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro l hl
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (hs l hl))

theorem w048080 (m : ℤ) :
    Real.log |(m : ℝ)| = ∑ l ∈ m.natAbs.primeFactors, (m.natAbs.factorization l : ℝ) * Real.log l := by
  have habs : |(m : ℝ)| = ((m.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

theorem w517731 : w008338 := by
  intro w878374 n r a₀ y m hr hnr hn _hm
  have w760918 : m.natAbs.primeFactors.filter (fun l => ¬ l ∣ w348110 a₀ y m) ⊆ m.natAbs.primeFactors :=
    Finset.filter_subset _ _
  have w463900 : ∀ l ∈ m.natAbs.primeFactors, 0 ≤ Real.log l := fun l hl =>
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_lt.le)
  have hT : (w375659 a₀ y m).primeFactors = m.natAbs.primeFactors.filter (fun l => ¬ l ∣ w348110 a₀ y m) := by
    ext l
    unfold w375659
    exact w922655 (fun q hq => Nat.prime_of_mem_primeFactors (w760918 hq))
      (fun q hq => Nat.one_le_iff_ne_zero.mp (w536956 (w760918 hq))) l
  have w006783 : Real.log (w375659 a₀ y m) = ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ w348110 a₀ y m),
      (m.natAbs.factorization l : ℝ) * Real.log l := by
    unfold w375659
    exact w013653 (fun q hq => (Nat.prime_of_mem_primeFactors (w760918 hq)).ne_zero) _
  have hU : ∑ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (w351046 r e a₀ y m) =
      ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ w348110 a₀ y m),
        ((w166787 r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
          ((w870789 r (m.natAbs.factorization l) : ℝ) * Real.log l) := by
    have h1 : ∀ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (w351046 r e a₀ y m) =
        ∑ l ∈ (m.natAbs.primeFactors.filter (fun l => ¬ l ∣ w348110 a₀ y m)).filter
            (fun l => w166787 r (m.natAbs.factorization l) = e),
          ((w166787 r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((w870789 r (m.natAbs.factorization l) : ℝ) * Real.log l) := by
      intro e _
      unfold w351046
      rw [hT, w013653 (fun q hq => (Nat.prime_of_mem_primeFactors
        (w760918 (Finset.filter_subset _ _ hq))).ne_zero) (fun l => w870789 r (m.natAbs.factorization l)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [(Finset.mem_filter.mp hl).2]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (fun l hl => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (w878374 n r _ hn hr hnr (w536956 (w760918 hl))).1)) _
  have key : ∀ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ w348110 a₀ y m),
      (m.natAbs.factorization l : ℝ) * Real.log l -
          ((w166787 r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((w870789 r (m.natAbs.factorization l) : ℝ) * Real.log l) ≤
        ((min (n - 1) (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l +
          n / r * ((m.natAbs.factorization l : ℝ) * Real.log l) := by
    intro l hl
    have h3 := (w878374 n r _ hn hr hnr (w536956 (w760918 hl))).2.2
    rw [Nat.cast_mul, min_comm] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (w463900 l (w760918 hl))
    calc _ = ((m.natAbs.factorization l : ℝ) - (w870789 r (m.natAbs.factorization l) : ℝ) *
          ((w166787 r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ)) * Real.log l := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  have h1 := Finset.sum_le_sum key
  have e1 : ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ w348110 a₀ y m),
      ((m.natAbs.factorization l : ℝ) * Real.log l -
          ((w166787 r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((w870789 r (m.natAbs.factorization l) : ℝ) * Real.log l)) =
      ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ w348110 a₀ y m),
          (m.natAbs.factorization l : ℝ) * Real.log l -
        ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ w348110 a₀ y m),
          ((w166787 r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((w870789 r (m.natAbs.factorization l) : ℝ) * Real.log l) := by
    rw [Finset.sum_sub_distrib]
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg w760918 (f := fun l =>
      ((min (n - 1) (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l +
        n / r * ((m.natAbs.factorization l : ℝ) * Real.log l))
    (fun l hl _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (w463900 l hl))
      (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (w463900 l hl))))
  have w694113 : ∑ l ∈ m.natAbs.primeFactors, (((min (n - 1) (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l +
        n / r * ((m.natAbs.factorization l : ℝ) * Real.log l)) =
      w372658 (n - 1) m + n / r * Real.log |(m : ℝ)| := by
    unfold w372658
    rw [Finset.sum_add_distrib, w048080, Finset.mul_sum]
  linarith [h1, e1, h2, w694113, w006783, hU]

end w439130.v447140
