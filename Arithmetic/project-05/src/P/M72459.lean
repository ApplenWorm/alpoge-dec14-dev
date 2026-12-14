module
public import P.M16620
public import P.M95130
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

private theorem w712168 (m : ℕ) : w856042 m ≤ 4 ^ w345509 m := by
  have hdvd : w856042 m ∣ primorial (w345509 m) := by
    unfold w856042 primorial w345509
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨Finset.le_sup (f := id) hp, Nat.prime_of_mem_primeFactors hp⟩
  refine (Nat.le_of_dvd (primorial_pos _) hdvd).trans ?_
  rcases Nat.eq_zero_or_pos (w345509 m) with h | h
  · rw [h]
    simp
  · exact (primorial_lt_four_pow _ h.ne').le

private theorem w497805 {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ))
    {n : ℤ} (hn : n ≠ 0) (w432456 : f.eval n = 0) : n.natAbs ≤ H := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr w432456
  have w745081 : trailingCoeff (X - C n) = -n := by
    rw [trailingCoeff_eq_coeff_zero] <;> simp [hn]
  have hdvd : n ∣ f.trailingCoeff := by
    rw [hq, trailingCoeff_mul, w745081]
    exact (dvd_neg.mpr (dvd_refl n)).mul_right _
  have h1 := Int.natAbs_le_of_dvd_ne_zero hdvd (trailingCoeff_nonzero_iff_nonzero.mpr hf)
  have h2 := hH f.natTrailingDegree
  rw [Int.abs_eq_natAbs] at h2
  have h3 : f.trailingCoeff.natAbs ≤ H := by exact_mod_cast h2
  omega

def w775228 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ n : ℤ, (N f.natDegree H : ℤ) ≤ |n| → log |(n : ℝ)| ≤ 6 * (w345509 (f.eval n).natAbs : ℝ)

def w748883 (K : ℕ → ℕ → ℕ → ℕ) (e H : ℕ) : ℕ := H + 2 + K e H 1 ^ 4

theorem w811036 {K : ℕ → ℕ → ℕ → ℕ} (h : w437712 K) :
    w775228 (w748883 K) := by
  intro f hsep w795580 H hH n hn
  have hf : f ≠ 0 := by
    rintro rfl
    simp at w795580
  set P := w345509 (f.eval n).natAbs with w799076
  set k : ℕ := K f.natDegree H 1 with w082246
  have hn' : H + 2 + k ^ 4 ≤ n.natAbs := by
    have h0 : ((H + 2 + k ^ 4 : ℕ) : ℤ) ≤ |n| := hn
    rw [Int.abs_eq_natAbs] at h0
    exact_mod_cast h0
  have w143865 : n ≠ 0 := by
    rintro rfl
    simp at hn'
  have w432456 : f.eval n ≠ 0 := fun h0 => by
    have := w497805 hf hH w143865 h0
    omega
  have hb := h f hsep H 1 hH n w143865 w432456
  have hx : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hxpos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr w143865)
  have hx1 : 1 ≤ |(n : ℝ)| := by
    rw [← hx]
    exact_mod_cast (show 1 ≤ n.natAbs by omega)
  have he : (1 / 2 : ℝ) ≤ (f.natDegree : ℝ) - 1 - 1 / (((1 : ℕ) : ℝ) + 1) := by
    have : (2 : ℝ) ≤ f.natDegree := by exact_mod_cast w795580
    norm_num
    linarith
  have hR : (w856042 (f.eval n).natAbs : ℝ) ≤ (4 : ℝ) ^ P := by
    exact_mod_cast w712168 _
  have w117673 : |(n : ℝ)| ^ (1 / 2 : ℝ) ≤ (k : ℝ) * 4 ^ P :=
    calc |(n : ℝ)| ^ (1 / 2 : ℝ) ≤ |(n : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / (((1 : ℕ) : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 he
      _ ≤ (k : ℝ) * (w856042 (f.eval n).natAbs : ℝ) := hb
      _ ≤ (k : ℝ) * 4 ^ P := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
  have hk : 0 < (k : ℝ) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · have : 0 < |(n : ℝ)| ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
      rw [h0] at w117673
      simp at w117673
      linarith
    · exact_mod_cast h0
  have w963490 : (k : ℝ) ^ 4 ≤ |(n : ℝ)| := by
    rw [← hx]
    exact_mod_cast (show k ^ 4 ≤ n.natAbs by omega)
  have w890963 : 4 * log (k : ℝ) ≤ log |(n : ℝ)| := by
    have := Real.log_le_log (by positivity) w963490
    rw [Real.log_pow] at this
    exact_mod_cast this
  have w463900 : 1 / 2 * log |(n : ℝ)| ≤ log (k : ℝ) + P * log 4 := by
    have := Real.log_le_log (by positivity) w117673
    rwa [Real.log_rpow hxpos, Real.log_mul hk.ne' (by positivity), Real.log_pow] at this
  have w360717 : 4 * log (4 : ℝ) ≤ 6 := by
    have h4 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have w137697 : log |(n : ℝ)| ≤ 4 * log 4 * P := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr w360717) hP]

theorem w946556 {N : ℕ → ℕ → ℕ} (h : w775228 N) :
    w523275 := by
  intro f hsep w795580
  set H := f.support.sup fun i => (f.coeff i).natAbs
  have hH : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    by_cases hi : f.coeff i = 0
    · simp [hi]
    · have := Finset.le_sup (f := fun i => (f.coeff i).natAbs) (mem_support_iff.mpr hi)
      rw [Int.abs_eq_natAbs]
      exact_mod_cast this
  refine ⟨1 / 6, by norm_num, N f.natDegree H, fun n hn => ?_⟩
  have := h f hsep w795580 H hH n hn
  linarith

theorem w120498 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable₂ (w748883 K) := by
  have hk : Computable fun p : ℕ × ℕ => K p.1 p.2 1 :=
    hK.comp (Computable.fst.pair (Computable.snd.pair (Computable.const 1)))
  have hmul := Primrec.nat_mul.to_comp
  have w081924 := Primrec.nat_add.to_comp
  have h4 : Computable fun p : ℕ × ℕ => K p.1 p.2 1 ^ 4 := by
    refine (hmul.comp (hmul.comp (hmul.comp hk hk) hk) hk).of_eq fun p => ?_
    ring
  exact w081924.comp (w081924.comp Computable.snd (Computable.const 2)) h4

end w387988
