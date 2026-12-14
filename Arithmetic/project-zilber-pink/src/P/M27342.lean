import Mathlib
import P.M33870
import P.M23285
import P.M79085
import P.M20776
import P.M64436
import P.M26184
import P.M58045
import P.M85065
import P.M13335

namespace v648205

namespace w507089

namespace w763134

open NumberField NumberField.InfinitePlace Filter Topology

open IsDedekindDomain v481545

private noncomputable def w210946 {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ k ∈ Finset.Ioc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private lemma w483701 {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ w210946 n v := by
  unfold w210946
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

private lemma w839291 {K : Type*} [Field K] [NumberField K] (n : ℕ) (hn : 1 ≤ n)
    (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if Ideal.absNorm v.asIdeal = n then Real.log n else 0) + w210946 n v := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons, pow_one]
  unfold w210946
  congr 1
  split_ifs with h
  · rw [h]
  · rfl

private lemma w584601 {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    w253713 K n = ∑ v ∈ (w919143 (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold w253713
  apply finsum_eq_sum_of_support_subset
  intro v w573381
  rw [Function.mem_support] at w573381
  obtain ⟨k, hk, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero w573381
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at w713276 with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · exact absurd rfl w713276

private lemma w387645 {K : Type*} [Field K] [NumberField K] (n : ℕ) (B : ℕ)
    (hB : n ≤ B) :
    w919021 K n = (((w919143 (K := K) B).toFinset.filter
      (fun v => Ideal.absNorm v.asIdeal = n)).card : ℝ) := by
  unfold w919021
  rw [← Set.ncard_coe_finset]
  congr 2
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
  constructor
  · intro h
    exact ⟨h ▸ hB, h⟩
  · intro h
    exact h.2

private lemma w929005 {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    w253713 K n = w919021 K n * Real.log n +
      ∑ v ∈ (w919143 (K := K) n).toFinset, w210946 n v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold w253713 w210946
    simp
  rw [w584601, Finset.sum_congr rfl (fun v _ => w839291 n hn v),
    Finset.sum_add_distrib, w387645 n n le_rfl]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma w452261 {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    w919021 K n * Real.log n ≤ w253713 K n := by
  rw [w929005 n]
  have := Finset.sum_nonneg (fun v (_ : v ∈ (w919143 (K := K) n).toFinset) =>
    w483701 n v)
  linarith

theorem w691118 (M : Type*) [Field M] [NumberField M] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s →
      (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 M))).primeIdealZetaSum s ≤
        Real.log (dedekindZeta M s).re + C := by
  set C : ℝ := (({v : HeightOneSpectrum (𝓞 M) | Ideal.absNorm v.asIdeal = 1}.ncard : ℕ) : ℝ)
    with hC
  refine ⟨C, fun s hs => ?_⟩
  set D : ℝ := (Module.finrank ℚ M : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  set b : ℕ → ℝ := fun n => w253713 M n / Real.log n / (n : ℝ) ^ s with hb
  have hE : LSeries (fun n ↦ (w253713 M n : ℂ) / (Real.log n : ℂ)) (s : ℂ) =
      ((∑' n, b n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1
    ext n
    rw [LSeries.term]
    split_ifs with h
    · simp [hb, h]
    · simp only [hb, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) n),
        Complex.ofReal_natCast]
  have hz : dedekindZeta M s = ((Real.exp (∑' n, b n) : ℝ) : ℂ) := by
    rw [v481545.w190263 (by simpa using hs), hE, Complex.ofReal_exp]
  rw [hz, Complex.ofReal_re, Real.log_exp]
  have w055743 : ∀ n, 0 ≤ b n := fun n =>
    div_nonneg (div_nonneg (w448728 n) (Real.log_natCast_nonneg n))
      (Real.rpow_nonneg (Nat.cast_nonneg n) s)
  have hbs : Summable b := by
    refine Summable.of_nonneg_of_le w055743 (fun n => ?_)
      ((Real.summable_nat_rpow_inv.mpr hs).mul_left D)
    simp only [hb]
    rw [div_eq_mul_inv _ ((n : ℝ) ^ s)]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s))
    rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h | h
    · rw [← h, div_zero]
      exact hD0
    · rw [div_le_iff₀ h]
      calc w253713 M n ≤ D * ArithmeticFunction.vonMangoldt n := w485372 n
        _ ≤ D * Real.log n := mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hD0
  have hc := v043024.w791304 (K := M) Set.univ hs
  have hg : HasSum (fun n : ℕ => b n + (if n = 1 then C else 0)) ((∑' n, b n) + C) :=
    hbs.hasSum.add (hasSum_ite_eq 1 C)
  refine hasSum_le (fun n => ?_) hc hg
  rw [Set.sep_univ]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have h0 : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by
        rw [Nat.cast_zero]
        exact Real.zero_rpow (by linarith)
      rw [h0, mul_zero]
      have := w055743 0
      simp only [show (0 : ℕ) ≠ 1 from by decide, ↓reduceIte, add_zero]
      exact this
    · have := w055743 1
      simp only [↓reduceIte, Nat.cast_one, Real.one_rpow, mul_one, hC]
      linarith
  · have hn1 : n ≠ 1 := by omega
    simp only [hn1, ↓reduceIte, add_zero, hb]
    have w463900 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have w036682 := w452261 (K := M) n
    unfold w919021 at w036682
    have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ hns.le
    rw [le_div_iff₀ w463900]
    exact w036682

end w763134

end w507089

end v648205
