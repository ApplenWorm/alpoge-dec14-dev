import P.M86531

section

noncomputable section

namespace w403962.w364144

open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

theorem w326852 (w : w759676.w897378 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    w759676.w481559 w (y * y') = w759676.w481559 w y + w759676.w481559 w y' := by
  unfold w759676.w481559
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

theorem w380887 (w : w759676.w897378 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    w759676.w481559 w (y / y') = w759676.w481559 w y - w759676.w481559 w y' := by
  have h := w326852 w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

theorem v182947 (w : w759676.w897378 L) (y : L) (n : ℕ) : w759676.w481559 w (y ^ n) = n *
    w759676.w481559 w y := by
  unfold w759676.w481559
  rw [map_pow, WithZero.log_pow]
  ring

theorem v755959 (w : w759676.w897378 L) (y : L) : w759676.w481559 w (-y) =
    w759676.w481559 w y := by
  unfold w759676.w481559
  rw [Valuation.map_neg]

theorem w536308 (w : w759676.w897378 L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ w759676.w481559 w y) ∧ (w.valuation L y = 1 ↔
        w759676.w481559 w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold w759676.w481559
  refine ⟨?_, ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem w061575 {w : w759676.w897378 L} {q : ℕ} (hw :
    w759676.v367619 w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : w.valuation L (u : L) = 1 := by
  rw [show (u : L) = algebraMap (𝓞 L) L (u : 𝓞 L) from (map_intCast _ _).symm,
    HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hw.1).coprime_iff_not_dvd.2 hu
  have h : ((a * q + b * u : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  rw [hab, Int.cast_one] at h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem w820033 {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619 w q) : 0 <
    w759676.w481559 w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [show (q : L) = algebraMap (𝓞 L) L (q : 𝓞 L) from (map_natCast _ _).symm,
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  obtain ⟨h1, h2⟩ := w536308 w (Nat.cast_ne_zero.2 hw.1.ne_zero)
  exact (h1.1 hlt.le).lt_of_ne fun h ↦ hlt.ne (h2.2 h.symm)

theorem w785858 {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619 w q)
    {m : ℕ} (hm : ¬ q ∣ m) :
    w759676.w481559 w (m : L) = 0 := by
  have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm (dvd_zero q))
  refine (w536308 w hm0).2.1 ?_
  exact_mod_cast w061575 hw (u := m) (by exact_mod_cast hm)

theorem w451696 {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619 w q) {n : ℕ}
    (hn : n ≠ 0) :
    w759676.w481559 w (n : L) = padicValNat q n * w759676.w481559 w (q : L) := by
  have w392499 : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h ↦ w392499 (h ▸ dvd_zero q)
  have w190203 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n q]
  rw [Nat.cast_mul, Nat.cast_pow, w326852 w (pow_ne_zero _ w190203) hm0, v182947,
    w785858 hw w392499, Nat.factorization_def n hw.1, add_zero]

theorem w101309 {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619 w q) {m : ℤ}
    (hm : m ≠ 0) :
    w759676.w481559 w (m : L) = padicValInt q m * w759676.w481559 w (q : L) := by
  have key : w759676.w481559 w (m : L) = w759676.w481559 w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h <;> conv_lhs => rw [h]
    · rw [Int.cast_natCast]
    · rw [Int.cast_neg, Int.cast_natCast, v755959]
  rw [key, w451696 hw (Int.natAbs_ne_zero.2 hm)]
  rfl

theorem w137888 {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619 w q) {a : ℚ}
    (ha : a ≠ 0) :
    w759676.w481559 w (a : L) = padicValRat q a * w759676.w481559 w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, w380887 w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    w101309 hw hnum, w451696 hw a.den_nz, padicValRat]
  ring

theorem w398225 (w : w759676.w897378 L) {x : L} (hx : IsIntegral ℤ x) :
    w.valuation L x ≤ 1 :=
  w.valuation_le_one (⟨x, hx⟩ : 𝓞 L)

theorem w572681 : w269147 := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < w759676.w481559 w (q : L) := Int.cast_pos.2 (w820033 hw)
  refine ⟨fun a ha ↦ ?_, fun y y' hy hy' ↦ ?_, fun y hy ↦ ?_⟩
  · rw [w759676.w397832, w137888 hw ha, Int.cast_mul, mul_div_assoc, div_self
      hq.ne', mul_one]
  · rw [w759676.w397832, w759676.w397832, w759676.w397832,
      w326852 w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := w536308 w hy
    rw [h1, h2, w759676.w397832, le_div_iff₀ hq, zero_mul, div_eq_zero_iff, or_iff_left
        hq.ne']
    constructor <;> norm_cast

theorem w859205 : w809290 := by
  intro L _ _ w q v y y' hw w573381 hyy' hy hy'
  have w961853 : (v : L) ≠ 0 := Int.cast_ne_zero.2 w573381
  have hy0 := left_ne_zero_of_mul_eq_one hyy'
  have w782155 := right_ne_zero_of_mul_eq_one hyy'
  have hint : ∀ z : L, z ≠ 0 → IsIntegral ℤ ((v : L) * z) → 0 ≤ w759676.w481559 w (v : L) +
      w759676.w481559 w z :=
    fun z hz h ↦ w326852 w w961853 hz ▸
      (w536308 w (mul_ne_zero w961853 hz)).1.1
        (w398225 w h)
  have h1 := hint y hy0 hy
  have h2 := hint y' w782155 hy'
  have h3 : w759676.w481559 w y + w759676.w481559 w y' = 0 := by
    rw [← w326852 w hy0 w782155, hyy']
    simp [w759676.w481559]
  rw [w101309 hw w573381] at h1 h2
  have w512847 : |w759676.w481559 w y| ≤ (padicValInt q v : ℤ) * w759676.w481559 w (q : L) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hq : (0 : ℝ) < w759676.w481559 w (q : L) := Int.cast_pos.2 (w820033 hw)
  rw [w759676.w397832, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  exact_mod_cast w512847

end w403962.w364144
