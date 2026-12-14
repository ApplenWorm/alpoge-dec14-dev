module
public import P.M93393

@[expose] public section

namespace w439130.w966260.w738162

open NumberField IsDedekindDomain w439130.w966260.Core

variable {L : Type} [Field L] [NumberField L]

theorem w382305 {w : w682678 L} {q : ℕ} (hw : Over w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : (u : 𝓞 L) ∉ w.asIdeal := by
  intro hmem
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hw.1).coprime_iff_not_dvd.2 hu
  have h : ((a * q + b * u : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  rw [hab, Int.cast_one] at h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem w061575 {w : w682678 L} {q : ℕ} (hw : Over w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : w.valuation L (u : L) = 1 := by
  rw [show (u : L) = algebraMap (𝓞 L) L (u : 𝓞 L) from (map_intCast _ _).symm,
    HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact w382305 hw hu

theorem w787358 {w : w682678 L} {q : ℕ} (hw : Over w q) : w.valuation L (q : L) < 1 := by
  rw [show (q : L) = algebraMap (𝓞 L) L (q : 𝓞 L) from (map_natCast _ _).symm,
    HeightOneSpectrum.valuation_lt_one_iff_mem]
  exact hw.2

theorem w398225 (w : w682678 L) {x : L} (hx : IsIntegral ℤ x) :
    w.valuation L x ≤ 1 := by
  rw [show x = algebraMap (𝓞 L) L ⟨x, hx⟩ from rfl]
  exact w.valuation_le_one _

theorem w587229 {w : w682678 L} {q : ℕ} {v : ℤ} {y y' : L} (hw : Over w q) (w573381 : v ≠ 0)
    (hyy' : y * y' = 1) (hy : IsIntegral ℤ ((v : L) * y)) (hy' : IsIntegral ℤ ((v : L) * y')) :
    0 < v121985 w (q : L) ∧ |v121985 w y| ≤ (padicValInt q v : ℤ) * v121985 w (q : L) := by
  haveI : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := q) v
  have w396826 : ¬ (q : ℤ) ∣ u := by
    rintro ⟨c, rfl⟩
    have hdvd : (q : ℤ) ^ (padicValInt q v + 1) ∣ v := ⟨c, hu.trans (by ring)⟩
    rcases (padicValInt_dvd_iff (padicValInt q v + 1) v).1 hdvd with h | h
    · exact w573381 h
    · omega
  have w263956 : (v : L) = (q : L) ^ padicValInt q v * (u : L) := by
    have h := congrArg (fun t : ℤ => (t : L)) hu
    push_cast at h
    exact h
  have w190203 : w.valuation L (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul_eq_one hyy')
  have w782155 : w.valuation L y' ≠ 0 := (Valuation.ne_zero_iff _).2 (right_ne_zero_of_mul_eq_one hyy')
  have w969545 : w.valuation L (q : L) ^ padicValInt q v ≠ 0 := pow_ne_zero _ w190203
  have w036701 : w.valuation L (v : L) = w.valuation L (q : L) ^ padicValInt q v := by
    rw [w263956, map_mul, map_pow, w061575 hw w396826, mul_one]
  have hb : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [← WithZero.log_one, WithZero.log_lt_log w190203 one_ne_zero]
    exact w787358 hw
  have key : ∀ z : L, w.valuation L z ≠ 0 → IsIntegral ℤ ((v : L) * z) →
      (padicValInt q v : ℤ) * WithZero.log (w.valuation L (q : L)) + WithZero.log (w.valuation L z) ≤ 0 := by
    intro z hz hint
    have h1 := w398225 w hint
    rw [map_mul, w036701] at h1
    rw [← WithZero.log_le_log (mul_ne_zero w969545 hz) one_ne_zero, WithZero.log_one,
      WithZero.log_mul w969545 hz, WithZero.log_pow, nsmul_eq_mul] at h1
    exact h1
  have h1 := key y hy0 hy
  have h2 := key y' w782155 hy'
  have h3 : WithZero.log (w.valuation L y) + WithZero.log (w.valuation L y') = 0 := by
    rw [← WithZero.log_mul hy0 w782155, ← map_mul, hyy', map_one, WithZero.log_one]
  unfold v121985
  refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem w624312 : w184548 := by
  intro L _ _ w q v y y' hw w573381 hyy' hy hy'
  obtain ⟨hq, hle⟩ := w587229 hw w573381 hyy' hy hy'
  have w255358 : (0 : ℝ) < (v121985 w (q : L) : ℝ) := by exact_mod_cast hq
  unfold w628036
  rw [abs_div, abs_of_pos w255358, div_le_iff₀ w255358]
  exact_mod_cast hle

end w439130.w966260.w738162
