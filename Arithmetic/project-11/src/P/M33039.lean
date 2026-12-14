import P.M93817

section

noncomputable section
namespace w403962.w820376.w262670
open NumberField IsDedekindDomain

namespace w975868

variable {L : Type} [Field L] [NumberField L]

theorem v232594 (w : w759676.w897378 L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    w759676.w481559 w (a * b) =
    w759676.w481559 w a + w759676.w481559 w b := by
  unfold w759676.w481559
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem w785858 {w : w759676.w897378 L} {q : ℕ} (hq : w759676.v367619 w q)
    {n : ℕ} (hn : ¬ q ∣ n) :
    w759676.w481559 w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map
        (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have w107972 : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [w759676.w481559, w107972]

theorem w329065 {w : w759676.w897378 L} {q : ℕ} (hq : w759676.v367619 w q) {n : ℕ} (hn
    : n ≠ 0) :
    w759676.w481559 w (n : L) = padicValNat q n * w759676.w481559 w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have w190203 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have w462571 : w759676.w481559 w ((q : L) ^ k) = k * w759676.w481559 w (q : L) := by
    unfold w759676.w481559
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, v232594 w (pow_ne_zero k w190203) (Nat.cast_ne_zero.2 hm0), w462571,
    w785858 hq hm, padicValNat.mul (pow_ne_zero k hq.1.ne_zero) hm0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm]
  simp

theorem w619190 {w : w759676.w897378 L} {q : ℕ} (hq : w759676.v367619 w q) {r : ℚ} (hr
    : r ≠ 0) :
    w759676.w481559 w (r : L) = padicValRat q r * w759676.w481559 w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : w759676.w481559 w (r.num : L) = w759676.w481559 w (r.num.natAbs : L) := by
    unfold w759676.w481559
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have w157548 : w759676.w481559 w (r : L) = w759676.w481559 w (r.num : L) -
      w759676.w481559 w (r.den : L) := by
    rw [Rat.cast_def]
    unfold w759676.w481559
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2
      (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [w157548, habs, w329065 hq hnum, w329065 hq r.den_nz, padicValRat, padicValInt]
  push_cast
  ring

variable [IsGalois ℚ L]

end w975868

end w403962.w820376.w262670
