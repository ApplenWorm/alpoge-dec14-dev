module
public import P.M75727
public import P.M02563
public import P.M10608

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130.w966260.Core NumberField IsDedekindDomain

namespace w931295

variable {L : Type} [Field L] [NumberField L]

theorem v232594 (w : w682678 L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v121985 w (a * b) = v121985 w a + v121985 w b := by
  unfold v121985
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem w656026 {ι : Type} (w : w682678 L) (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    v121985 w (∏ i ∈ s, f i) = ∑ i ∈ s, v121985 w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v121985]
  | insert a s w994966 ih =>
    rw [Finset.prod_insert w994966, Finset.sum_insert w994966,
      v232594 w (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem w785858 {w : w682678 L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : ¬ q ∣ n) :
    v121985 w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have w107972 : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [v121985, w107972]

theorem w329065 {w : w682678 L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : n ≠ 0) :
    v121985 w (n : L) = padicValNat q n * v121985 w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have w190203 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have w462571 : v121985 w ((q : L) ^ k) = k * v121985 w (q : L) := by
    unfold v121985
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, v232594 w (pow_ne_zero k w190203) (Nat.cast_ne_zero.2 hm0), w462571,
    w785858 hq hm, padicValNat.mul (pow_ne_zero k hq.1.ne_zero) hm0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm]
  simp

theorem w619190 {w : w682678 L} {q : ℕ} (hq : Over w q) {r : ℚ} (hr : r ≠ 0) :
    v121985 w (r : L) = padicValRat q r * v121985 w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : v121985 w (r.num : L) = v121985 w (r.num.natAbs : L) := by
    unfold v121985
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have w157548 : v121985 w (r : L) = v121985 w (r.num : L) - v121985 w (r.den : L) := by
    rw [Rat.cast_def]
    unfold v121985
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [w157548, habs, w329065 hq hnum, w329065 hq r.den_nz, padicValRat, padicValInt]
  push_cast
  ring

theorem w985309 {w : w682678 L} {q : ℕ} (hq : Over w q) : v121985 w (q : L) ≠ 0 := by
  have w190203 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have w463900 := (WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 w190203) one_ne_zero).2 hlt
  rw [WithZero.log_one] at w463900
  unfold v121985
  omega

variable [IsGalois ℚ L]

theorem w840073 {w : w682678 L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, w628036 w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have hsum : ∑ g : L ≃ₐ[ℚ] L, v121985 w (g y) = padicValRat q (Algebra.norm ℚ y) * v121985 w (q : L) := by
    rw [← w656026 w _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
      eq_ratCast, w619190 hq hN]
  have w713276 : (v121985 w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (w985309 hq)
  rw [finsum_eq_sum_of_fintype]
  unfold w628036
  rw [← Finset.sum_div, ← Int.cast_sum, hsum, Int.cast_mul, mul_div_cancel_right₀ _ w713276]

theorem w150936 (w : Nat.Primes → w682678 L) (hw : ∀ q : Nat.Primes, Over (w q) q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, w628036 (w q) q (g y) * Real.log q =
      Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have w220495 : ∀ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, w628036 (w q) q (g y) * Real.log q =
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ) := by
    intro q
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype, w840073 (hw q) hy]
  have hfin : (Function.support fun q : Nat.Primes =>
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ)).Finite :=
    (w249689.w131666.w862778 hN).subset fun q hq h => hq (by simp [h])
  have hsum := (w249689.w131666.w300523 hN).tsum_eq
  rw [tsum_eq_finsum hfin] at hsum
  rw [finsum_congr w220495, hsum]

theorem w481643 (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g y)‖ = -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [finsum_eq_sum_of_fintype, Finset.sum_neg_distrib,
    ← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms, eq_ratCast, map_ratCast,
    Complex.norm_ratCast]

end w931295

open w931295 in
theorem w203560 : w914026 := by
  intro L _ _ _ w τ y hw hy
  unfold w039379
  simp only [id]
  rw [w150936 w hw hy, w481643 τ hy, add_neg_cancel, zero_div]

end w439130.w966260.w930355
