module

public import P.M48857
public import P.M48539

@[expose] public section

namespace w883580

open Real Filter Topology NumberField

variable (L : Type*) [Field L] [NumberField L]

open scoped Classical in
noncomputable def w863871 (ε : ℝ) (n : ℕ) : ℝ :=
  if n ∈ w844987 L then (n : ℝ) ^ (-(1 + ε)) else 0

noncomputable def w389671 (ε : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then (w509079 L n : ℝ) * (n : ℝ) ^ (-(1 + ε)) else 0

theorem w994527 {n : ℕ} (hd : (n : ℤ) ∣ discr L) : n ∉ w844987 L := by
  rintro ⟨_, h⟩
  simp [w761053, hd] at h

theorem w971146 (ε : ℝ) (n : ℕ) : 0 ≤ w863871 L ε n := by
  unfold w863871
  split_ifs <;> positivity

theorem w775462 {ε : ℝ} (hε : 0 < ε) : Summable (w863871 L ε) := by
  refine Summable.of_nonneg_of_le (w971146 L ε) (fun n => ?_)
    (Real.summable_nat_rpow.mpr (by linarith : -(1 + ε) < -1))
  unfold w863871
  split_ifs
  · exact le_rfl
  · positivity

theorem w263511 (ε : ℝ) :
    ((∑' n, w389671 L ε n : ℝ) : ℂ) =
      ∑' p : Nat.Primes, (w509079 L p : ℂ) * (p : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) := by
  have h1 : ∑' n, w389671 L ε n =
      ∑' p : Nat.Primes, (w509079 L p : ℝ) * (p : ℝ) ^ (-(1 + ε)) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime})
      (fun n hn => by
        by_contra h
        simp only [Set.mem_ofPred_eq] at h
        exact hn (by simp [w389671, h]))]
    exact tsum_congr fun p => by simp [w389671, show Nat.Prime (p : ℕ) from p.2]
  rw [h1, Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  ring_nf

noncomputable def w242458 : Finset ℕ :=
  (discr L).natAbs.primeFactors

theorem w323427 {n : ℕ} : n ∈ w242458 L ↔ n.Prime ∧ (n : ℤ) ∣ discr L := by
  rw [w242458, Nat.mem_primeFactors, Int.ofNat_dvd_left]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, Int.natAbs_ne_zero.mpr (discr_ne_zero L)⟩

open scoped Classical in
theorem w285312 [IsGalois ℚ L] (ε : ℝ) (n : ℕ) :
    w389671 L ε n = Module.finrank ℚ L * w863871 L ε n +
      if n ∈ w242458 L then w389671 L ε n else 0 := by
  by_cases hD : n ∈ w242458 L
  · have hs := w994527 L ((w323427 L).1 hD).2
    simp [w863871, hs, hD]
  · simp only [hD, ↓reduceIte, add_zero]
    by_cases hp : n.Prime
    · have hd : ¬ (n : ℤ) ∣ discr L := fun h => hD ((w323427 L).2 ⟨hp, h⟩)
      simp only [w389671, hp, ↓reduceIte, w001740 L hp hd, w863871]
      split_ifs <;> simp
    · have hs : n ∉ w844987 L := fun h => hp h.1
      simp [w389671, w863871, hp, hs]

theorem w558927 (ε : ℝ) (n : ℕ) : 0 ≤ w389671 L ε n := by
  unfold w389671
  split_ifs <;> positivity

theorem w954340 {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    w389671 L ε n ≤ w509079 L n := by
  unfold w389671
  split_ifs with hp
  · have h1 : (n : ℝ) ^ (-(1 + ε)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith)
    calc (w509079 L n : ℝ) * (n : ℝ) ^ (-(1 + ε)) ≤ (w509079 L n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = w509079 L n := mul_one _
  · exact Nat.cast_nonneg _

open scoped Classical in
theorem w717390 [IsGalois ℚ L] {ε : ℝ} (hε : 0 < ε) :
    ∑' n, w389671 L ε n =
      Module.finrank ℚ L * ∑' n, w863871 L ε n + ∑ n ∈ w242458 L, w389671 L ε n := by
  have hfin : ∀ n ∉ w242458 L,
      (if n ∈ w242458 L then w389671 L ε n else 0) = 0 := fun n hn => by simp [hn]
  rw [tsum_congr (w285312 L ε), Summable.tsum_add ((w775462 L hε).mul_left _)
    (summable_of_ne_finset_zero hfin), tsum_mul_left, tsum_eq_sum hfin]
  congr 1
  exact Finset.sum_congr rfl fun n hn => by simp [hn]

theorem w225785 [IsGalois ℚ L] :
    ∃ K : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |Module.finrank ℚ L * ∑' n, w863871 L ε n - Real.log (1 / ε)| ≤ K := by
  obtain ⟨h, hh, heq⟩ := w191062 L
  set ρ : ℝ := ‖((dedekindZeta_residue L : ℝ) : ℂ)‖ with w782590
  have hρ : ρ ≠ 0 := by
    rw [w782590, Complex.norm_real]
    exact norm_ne_zero_iff.mpr (dedekindZeta_residue_ne_zero L)
  set K' : ℝ := ∑ n ∈ w242458 L, (w509079 L n : ℝ) with hK'
  have hopen : IsOpen {w : ℂ | 1 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have w270960 : ContinuousAt h 1 :=
    (hh.differentiableAt (hopen.mem_nhds (show (1 : ℝ) / 2 < (1 : ℂ).re by
      rw [Complex.one_re]; norm_num))).continuousAt
  have hw : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (1 : ℂ)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds
  have hw1 : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const.add continuous_id).tendsto' 0 1 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show 1 < 1 + ε
      have : (0 : ℝ) < ε := hε
      linarith
  have hres := ((Real.continuousAt_log hρ).tendsto.comp
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT L).comp hw1).norm)
  have w855972 := (Metric.tendsto_nhds.mp hres) 1 one_pos
  have w420040 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖h ((1 + ε : ℝ) : ℂ)‖ < ‖h 1‖ + 1 :=
    hw.eventually (w270960.norm.eventually (eventually_lt_nhds (by linarith)))
  refine ⟨(|Real.log ρ| + 1) + (‖h 1‖ + 1) + K', ?_⟩
  filter_upwards [w855972, w420040, self_mem_nhdsWithin] with ε hl hb hε
  have hε0 : (0 : ℝ) < ε := hε
  set w : ℂ := ((1 + ε : ℝ) : ℂ) with w381514
  have w795422 : 1 < w.re := by
    rw [w381514, Complex.ofReal_re]
    linarith
  set S := ∑' n, w389671 L ε n with hS
  have hnorm : ‖dedekindZeta L w‖ = Real.exp (S + (h w).re) := by
    rw [heq w w795422, ← w263511, Complex.norm_exp, Complex.add_re,
      Complex.ofReal_re]
  have w205120 : Real.log ‖dedekindZeta L w‖ = S + (h w).re := by
    rw [hnorm, Real.log_exp]
  have hpos : 0 < ‖dedekindZeta L w‖ := by
    rw [hnorm]
    exact Real.exp_pos _
  have hl' : |Real.log ε + Real.log ‖dedekindZeta L w‖ - Real.log ρ| < 1 := by
    have e : ‖(((1 + ε : ℝ) : ℂ) - 1) * dedekindZeta L w‖ = ε * ‖dedekindZeta L w‖ := by
      rw [norm_mul]
      congr 1
      rw [show ((1 + ε : ℝ) : ℂ) - 1 = (ε : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε0]
    rw [← Real.log_mul hε0.ne' hpos.ne', ← e, ← Real.dist_eq]
    simpa [Function.comp_def, w381514] using hl
  have hD := w717390 L hε0
  have hD0 : 0 ≤ ∑ n ∈ w242458 L, w389671 L ε n :=
    Finset.sum_nonneg fun n _ => w558927 L ε n
  have hD1 : ∑ n ∈ w242458 L, w389671 L ε n ≤ K' :=
    Finset.sum_le_sum fun n _ => w954340 L hε0 n
  have w048289 : |(h w).re| ≤ ‖h 1‖ + 1 := (Complex.abs_re_le_norm _).trans hb.le
  have w365878 : |Real.log ε + Real.log ‖dedekindZeta L w‖| ≤ |Real.log ρ| + 1 := by
    have := abs_sub_abs_le_abs_sub (Real.log ε + Real.log ‖dedekindZeta L w‖) (Real.log ρ)
    linarith
  have w036682 : Module.finrank ℚ L * ∑' n, w863871 L ε n - Real.log (1 / ε) =
      (Real.log ε + Real.log ‖dedekindZeta L w‖) - (h w).re -
        ∑ n ∈ w242458 L, w389671 L ε n := by
    rw [w205120, one_div, Real.log_inv, hS, hD]
    ring
  rw [w036682]
  calc |(Real.log ε + Real.log ‖dedekindZeta L w‖) - (h w).re -
        ∑ n ∈ w242458 L, w389671 L ε n|
      ≤ |Real.log ε + Real.log ‖dedekindZeta L w‖| + |(h w).re| +
          |∑ n ∈ w242458 L, w389671 L ε n| := by
        refine (abs_sub _ _).trans ?_
        exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ (|Real.log ρ| + 1) + (‖h 1‖ + 1) + K' := by
        rw [abs_of_nonneg hD0]
        linarith

end w883580
