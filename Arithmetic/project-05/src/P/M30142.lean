module
public import P.M11679
public import P.M80375

@[expose] public section

namespace w000636

open NumberField IsDedekindDomain Module w351061 w387988 Polynomial

private lemma w848680 (v : HeightOneSpectrum (𝓞 ℚ)) (a : ℤ) :
    v.valuation ℚ (a : ℚ) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ)]
  exact v.valuation_le_one _

private lemma w203680 (v : HeightOneSpectrum (𝓞 ℚ)) (a : ℤ) :
    v.valuation ℚ (a : ℚ) = 1 ↔ (a : 𝓞 ℚ) ∉ v.asIdeal := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ)]
  exact HeightOneSpectrum.valuation_eq_one_iff_notMem (R := 𝓞 ℚ) (K := ℚ) (v := v)

private lemma w464761 (v : HeightOneSpectrum (𝓞 ℚ)) (S : Finset ℕ)
    {u : ℤ} (hu : u ≠ 0) (w625383 : ∀ p ∈ u.natAbs.primeFactors, p ∈ S)
    (hP : (((∏ p ∈ S, p : ℕ) : ℤ) : 𝓞 ℚ) ∉ v.asIdeal) : (u : 𝓞 ℚ) ∉ v.asIdeal := by
  intro hmem
  have habs : ((u.natAbs : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
    rcases Int.natAbs_eq u with h | h
    · rw [h, Int.cast_natCast] at hmem; exact hmem
    · rw [h, Int.cast_neg, neg_mem_iff, Int.cast_natCast] at hmem; exact hmem
  rw [Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.2 hu), Nat.cast_prod] at habs
  obtain ⟨p, hp, w710571⟩ := Ideal.IsPrime.prod_mem_iff.1 habs
  rw [Nat.cast_pow] at w710571
  have hp' : ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := v.isPrime.mem_of_pow_mem _ w710571
  apply hP
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun q : ℕ => q) (w625383 p hp)
  rw [Int.cast_natCast, hk, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hp'

private lemma w905452 {x y : ℤ} (hy : 0 < y) (hxy : IsCoprime x y) :
    ht ((x : ℚ) / (y : ℚ)) = Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
  have hc : Nat.Coprime x.natAbs y.natAbs := Int.isCoprime_iff_gcd_eq_one.1 hxy
  have hn := Rat.num_div_eq_of_coprime hy hc
  have hd := Rat.den_div_eq_of_coprime hy hc
  unfold ht
  rw [finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, hn]
  congr 1
  have hd' : (((x / y : ℚ).den : ℤ) : ℝ) = (y : ℝ) := by rw [hd]
  push_cast at hd'
  rw [Nat.cast_max, hd', abs_of_pos (by exact_mod_cast hy : (0 : ℝ) < y)]
  simp [Nat.cast_natAbs]

private lemma w824046 {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y) :
    ht ((x : ℚ) / (y : ℚ)) = Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
  rcases hy.lt_or_gt with hy | hy
  · have h := w905452 (neg_pos.2 hy) hxy.neg_neg
    have he : (((-x : ℤ) : ℚ) / ((-y : ℤ) : ℚ)) = (x : ℚ) / (y : ℚ) := by
      push_cast; exact neg_div_neg_eq _ _
    rw [he] at h
    rw [h]
    push_cast
    rw [abs_neg, abs_neg]
  · exact w905452 hy hxy

private lemma w134291 (n : ℕ) (f : ℤ[X]) :
    w081043 (AlgebraicClosure ℚ) n (f.map (algebraMap ℤ ℚ)) = w081043 ℂ n f := by
  unfold w081043
  have w795580 : (f.map (algebraMap ℤ ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f
  have w102701 := (IsAlgClosed.splits ((f.map (algebraMap ℤ ℚ)).map
    (algebraMap ℚ (AlgebraicClosure ℚ)))).image_rootSet
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure ℚ))
  rw [w795580, ← rootSet_map (T := ℚ) (R := ℂ) f, ← w102701]
  congr 1
  exact (Set.ncard_image_of_injective _
    (RingHom.injective
      (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure ℚ)).toRingHom)).symm

private lemma w376487 {n : ℕ} {f : ℤ[X]} (hf : f.natDegree ≤ n) {H : ℝ} (m : ℤ)
    (hH : ∀ i, |(f.coeff i : ℝ)| ≤ H) :
    w155489 (f.map (algebraMap ℤ ℚ)) ≤
      (n + 1) * Real.log (max (max H |(m : ℝ)|) 2) := by
  have w795580 : (f.map (algebraMap ℤ ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f
  have hL : 0 ≤ Real.log (max (max H |(m : ℝ)|) 2) :=
    Real.log_nonneg (by linarith [le_max_right (max H |(m : ℝ)|) 2])
  unfold w155489
  rw [w795580]
  calc ∑ i ∈ Finset.range (f.natDegree + 1), ht ((f.map (algebraMap ℤ ℚ)).coeff i)
      ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), Real.log (max (max H |(m : ℝ)|) 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [coeff_map, algebraMap_int_eq, eq_intCast, w602686]
        refine Real.log_le_log (by positivity) (max_le ?_ ?_)
        · exact (hH i).trans ((le_max_left _ _).trans (le_max_left _ _))
        · exact le_max_of_le_right one_le_two
    _ = (f.natDegree + 1) * Real.log (max (max H |(m : ℝ)|) 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (n + 1) * Real.log (max (max H |(m : ℝ)|) 2) := by
        gcongr

private lemma w588118 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    w698540 (w241348 (((∏ p ∈ S, p : ℕ) : ℤ) : ℚ)) ≤ 2 * ∑ p ∈ S, Real.log p := by
  refine (w790976 _).trans ?_
  have hP : (1 : ℝ) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    exact Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero))
  rw [w602686]
  push_cast at hP ⊢
  rw [abs_of_nonneg (by positivity), max_eq_left hP,
    Real.log_prod (fun p hp => by exact_mod_cast (hS p hp).ne_zero)]

private lemma w664137 {n : ℕ} {c : ℝ} (hc : w344541 1 n 1 c) :
    w855830 n (4 + |c| * (n + 3)) := by
  unfold w855830
  intro f hfd w432456 H S hS m u x y hH hm hu w625383 hxy heq
  set L := Real.log (max (max H |(m : ℝ)|) 2) with w842274
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (le_max_right _ _)
  have w203211 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hsum : 0 ≤ ∑ p ∈ S, Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have hc' : 0 ≤ 4 + |c| * (n + 3) := by positivity
  by_cases hy : y = 0
  · subst hy
    have hx : |x| = 1 := Int.isUnit_iff_abs_eq.1 (isCoprime_zero_right.1 hxy)
    have hx' : |(x : ℝ)| = 1 := by rw [← Int.cast_abs, hx, Int.cast_one]
    rw [hx', Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.log_one]
    exact mul_nonneg hc' (by linarith)
  · set P : ℕ := ∏ p ∈ S, p with w799076
    have hP0 : ((P : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast Finset.prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero
    have w795580 : (f.map (algebraMap ℤ ℚ)).natDegree = f.natDegree :=
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f
    have hw : w514986 (w241348 ((P : ℤ) : ℚ)) (u : ℚ) := by
      refine ⟨Int.cast_ne_zero.2 hu, fun v w573381 => ?_⟩
      rw [w172054 hP0, not_not, w203680] at w573381
      rw [w203680]
      exact w464761 v S hu w625383 w573381
    have w365541 : w009707 n (f.map (algebraMap ℤ ℚ)) (x : ℚ) (y : ℚ) = (m : ℚ) * (u : ℚ) := by
      have h := congrArg (Int.cast : ℤ → ℚ) heq
      unfold w009707 at h ⊢
      push_cast at h
      simpa [coeff_map] using h
    have key := hc ℚ (finrank_self ℚ) (f.map (algebraMap ℤ ℚ)) (w795580.le.trans hfd)
      (by rw [w134291]; exact w432456)
      (fun i => by rw [coeff_map, algebraMap_int_eq, eq_intCast]; exact isIntegral_algebraMap)
      (w241348 ((P : ℤ) : ℚ)) (m : ℚ) (u : ℚ) (x : ℚ) (y : ℚ) (Int.cast_ne_zero.2 hm) hw
      (Int.cast_ne_zero.2 hy) (fun v _ => w848680 v x)
      (fun v _ => w848680 v y) w365541
    rw [w824046 hy hxy, Rat.numberField_discr, Int.cast_one, abs_one,
      Real.log_one, add_zero] at key
    have hA := w588118 S hS
    have hB : ht (m : ℚ) ≤ L := by
      rw [w602686]
      refine Real.log_le_log (by positivity) (max_le ?_ ?_)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact le_max_of_le_right one_le_two
    have hC := w376487 hfd m hH
    have w819175 : 0 ≤ w155489 (f.map (algebraMap ℤ ℚ)) :=
      Finset.sum_nonneg fun i _ => w552000 _
    have w562137 : c * (1 + w155489 (f.map (algebraMap ℤ ℚ))) ≤ |c| * ((n + 3) * L) := by
      calc c * (1 + w155489 (f.map (algebraMap ℤ ℚ)))
          ≤ |c| * (1 + w155489 (f.map (algebraMap ℤ ℚ))) :=
            mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
        _ ≤ |c| * ((n + 3) * L) := by
            gcongr; nlinarith
    have w863149 : 0 ≤ |c| * (n + 3) * ∑ p ∈ S, Real.log (p : ℝ) := by positivity
    nlinarith

def w761218 (c : ℕ → ℕ) (n : ℕ) : ℕ := 4 + c n * (n + 3)

theorem w744706 {c c' : ℕ → ℕ} (h : ∀ n, c n ≤ c' n) (n : ℕ) :
    w761218 c n ≤ w761218 c' n := by
  unfold w761218
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h n)) 4

theorem w815088 {c : ℕ → ℕ} (hc : Computable c) :
    Computable (w761218 c) :=
  Primrec.nat_add.to_comp.comp (Computable.const 4)
    (Primrec.nat_mul.to_comp.comp hc
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 3)))

theorem w435216 {c : ℕ → ℕ} (hc : ∀ n, 3 ≤ n → w344541 1 n 1 (c n)) :
    w403014 (w761218 c) := by
  intro n hn
  have hcast : ((w761218 c n : ℕ) : ℝ) = 4 + |((c n : ℕ) : ℝ)| * (n + 3) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    unfold w761218
    push_cast
    ring
  rw [hcast]
  exact w664137 (hc n hn)

end w000636
