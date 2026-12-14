import P.M83913
import P.M17921
import P.M38322

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v476208
open w439130.w705092.w541206 HahnSeries
open w321728 w699403


private theorem w942650 {E : Type} [Field E] (x : E⸨X⸩) (k : ℤ) (hx : ∀ n < k, x.coeff n = 0) :
    x = single k 1 * ofPowerSeries ℤ E (PowerSeries.mk fun n : ℕ => x.coeff (n + k)) := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by ring⟩
  rw [coeff_single_mul_add, one_mul]
  rcases lt_or_ge m 0 with hm | hm
  · rw [hx _ (by omega), ofPowerSeries_apply, embDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    simp at hj
    omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

private theorem w005638 {a b : ℕ} (hab : a.Coprime b) {m m' : Fin 2 →₀ ℕ} (hm1 : m 1 < a) (w293533 : m' 1 < a)
    (ha : 0 < a) (heq : m 0 * a + m 1 * b = m' 0 * a + m' 1 * b) : m = m' := by
  have w245098 : m 1 * b ≡ m' 1 * b [MOD a] := by
    have h1 := congrArg (· % a) heq
    simp only [Nat.add_comm (m 0 * a), Nat.add_comm (m' 0 * a), Nat.add_mul_mod_self_right] at h1
    exact h1
  have h1 : m 1 = m' 1 := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime hab w245098) hm1 w293533
  have h0 : m 0 = m' 0 := by
    rw [h1] at heq
    exact Nat.eq_of_mul_eq_mul_right ha (by omega)
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem w108451 {E : Type} [Field E] (a : ℕ) :
    (single (1 : ℤ) (1 : E)) ^ a * single (-(a : ℤ)) 1 = 1 := by
  rw [single_pow, single_mul_single]
  simp

private theorem w895477 {E : Type} [Field E] {a b : ℕ} {y z : E⸨X⸩} {F : MvPolynomial (Fin 2) E}
    {Y Z : PowerSeries E} (w315501 : y = single (-(a : ℤ)) 1 * ofPowerSeries ℤ E Y)
    (w023101 : z = single (-(b : ℤ)) 1 * ofPowerSeries ℤ E Z) (hF : w707149 a b y z F) :
    Z ^ a - Y ^ b + ∑ m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support,
      PowerSeries.C ((F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m) *
        PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) * Y ^ m 0 * Z ^ m 1 = 0 := by
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  set s := single (1 : ℤ) (1 : E) with hs
  have hY : ofPowerSeries ℤ E Y = s ^ a * y := by
    rw [w315501, ← mul_assoc, w108451, one_mul]
  have w512847 : ofPowerSeries ℤ E Z = s ^ b * z := by
    rw [w023101, ← mul_assoc, w108451, one_mul]
  have hX : ofPowerSeries ℤ E PowerSeries.X = s := ofPowerSeries_X
  have hFH : F = MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b + H := by rw [hH]; ring
  have w835976 : z ^ a - y ^ b + ∑ m ∈ H.support, algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1) = 0 := by
    have h0 := hF.1
    rw [hFH, map_add, map_sub, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at h0
    simpa [Fin.prod_univ_two] using h0
  apply ofPowerSeries_injective (Γ := ℤ)
  rw [map_zero, map_add, map_sub, map_sum, map_pow, map_pow, hY, w512847]
  have w220495 : ∀ m ∈ H.support, ofPowerSeries ℤ E (PowerSeries.C (H.coeff m) *
      PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) * Y ^ m 0 * Z ^ m 1) =
      s ^ (a * b) * (algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1)) := by
    intro m hm
    have hlt := hF.2 m hm
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hX, hY, w512847, ofPowerSeries_C, w752861,
      HahnSeries.C_apply]
    obtain ⟨d, hd⟩ : ∃ d, a * b = d + (m 0 * a + m 1 * b) := ⟨a * b - (m 0 * a + m 1 * b), by omega⟩
    rw [hd, Nat.add_sub_cancel, _root_.pow_add]
    ring
  rw [Finset.sum_congr rfl w220495, ← Finset.mul_sum]
  calc (s ^ b * z) ^ a - (s ^ a * y) ^ b + s ^ (a * b) * ∑ m ∈ H.support, algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1)
      = s ^ (a * b) * (z ^ a - y ^ b + ∑ m ∈ H.support, algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm b a]
        ring
    _ = 0 := by rw [w835976, mul_zero]


theorem w201527 : w934272 := by
  intro E _ _ v a b y z F B ha hb hab hy hz hF hB w310462 w552476 w
  have w315501 := w942650 y (-(a : ℤ)) hy.2
  have w023101 := w942650 z (-(b : ℤ)) hz.2
  set Y := PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)) with w850221
  set Z := PowerSeries.mk fun n : ℕ => z.coeff (n + -(b : ℤ)) with w508491
  have hrel := w895477 w315501 w023101 hF
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  have w710140 : ∀ k : ℕ, PowerSeries.coeff k Y = y.coeff ((k : ℤ) - a) := by
    intro k
    rw [w850221, PowerSeries.coeff_mk, sub_eq_add_neg]
  have w037462 : ∀ k : ℕ, PowerSeries.coeff k Z = z.coeff ((k : ℤ) - b) := by
    intro k
    rw [w508491, PowerSeries.coeff_mk, sub_eq_add_neg]
  have w597482 : PowerSeries.constantCoeff Y = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, w710140]
    simpa using hy.1
  have w019127 : PowerSeries.constantCoeff Z = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, w037462]
    simpa using hz.1
  have hbounds : ∀ m ∈ H.support, m 0 < b ∧ m 1 < a := by
    intro m hm
    have hlt := hF.2 m hm
    refine ⟨?_, ?_⟩ <;> by_contra hc <;> simp only [not_lt] at hc <;> nlinarith
  have hw : ∀ m ∈ H.support, 1 ≤ a * b - (m 0 * a + m 1 * b) ∧ a * b - (m 0 * a + m 1 * b) ≤ a * b := by
    intro m hm
    have hlt := hF.2 m hm
    omega
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => a * b - (m 0 * a + m 1 * b)) H.support := by
    intro m hm m' hm' heq
    have hlt := hF.2 m hm
    have hlt' := hF.2 m' hm'
    exact w005638 hab (hbounds m hm).2 (hbounds m' hm').2 ha (by simp only at heq; omega)
  have he : ∀ m ∈ H.support, m 0 ≤ b := fun m hm => (hbounds m hm).1.le
  have hf : ∀ m ∈ H.support, m 1 ≤ a := fun m hm => (hbounds m hm).2.le
  have w881476 : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k := fun k => by rw [w710140]; exact w310462 k
  have w892869 : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k := fun k hk => by rw [w037462]; exact w552476 k hk
  refine ⟨fun hva => ?_, fun w573381 => ?_⟩
  · have w354342 : 4 * a + 2 * b + 6 ≤ 2 ^ (a * b + 5) := by
      obtain ⟨n, hn⟩ : ∃ n, n = a * b := ⟨_, rfl⟩
      have han : a ≤ n := hn ▸ Nat.le_mul_of_pos_right a hb
      have w872332 : b ≤ n := hn ▸ Nat.le_mul_of_pos_left b ha
      have htwo : n < 2 ^ n := Nat.lt_two_pow_self
      rw [← hn, _root_.pow_add]
      norm_num
      omega
    rw [← w037462]
    calc v (PowerSeries.coeff w Z) ≤ (B * 2 ^ (4 * a + 2 * b + 6)) ^ w :=
          w427913 v H.support H.coeff (fun m => a * b - (m 0 * a + m 1 * b)) (fun m => m 0)
            (fun m => m 1) a b Y Z B w597482 w019127 hrel hw hinj he hf hB w881476 w892869 hva w
      _ ≤ (B * 2 ^ 2 ^ (a * b + 5)) ^ w := by
          gcongr
          · norm_num
  · rw [← w037462]
    exact w367723 v H.support H.coeff (fun m => a * b - (m 0 * a + m 1 * b)) (fun m => m 0)
      (fun m => m 1) a b Y Z B w597482 w019127 hrel hw hinj hB w881476 w892869 w573381 (Nat.cast_ne_zero.mpr ha.ne') w

end w439130.w705092.w541206.v476208
