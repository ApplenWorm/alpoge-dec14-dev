module

public import P.M55102

@[expose] public section

namespace w387988

private lemma w807105 {r : ℝ} (hr : 1 < r) (e : ℕ) :
    (e + 1 : ℝ) ≤ max 1 (1 / (r - 1)) * r ^ e := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hB : 1 + (e : ℝ) * (r - 1) ≤ r ^ e := by
    have h := one_add_mul_le_pow (a := r - 1) (by linarith) e
    rwa [add_sub_cancel] at h
  have hK1 : (1 : ℝ) ≤ max 1 (1 / (r - 1)) := le_max_left _ _
  have hK2 : 1 / (r - 1) ≤ max 1 (1 / (r - 1)) := le_max_right _ _
  have hKr : 1 ≤ max 1 (1 / (r - 1)) * (r - 1) := (div_le_iff₀ hr1).mp hK2
  calc (e + 1 : ℝ) ≤ max 1 (1 / (r - 1)) * (1 + e * (r - 1)) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg e : (0 : ℝ) ≤ e) (sub_nonneg.mpr hKr)]
    _ ≤ max 1 (1 / (r - 1)) * r ^ e := mul_le_mul_of_nonneg_left hB (by linarith)

private lemma w891139 {δ : ℝ} (hδ : 0 < δ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (e + 1 : ℝ) ≤ (if p < ⌈(2 : ℝ) ^ (1 / δ)⌉₊ then max 1 (1 / ((2 : ℝ) ^ δ - 1)) else 1) *
      ((p : ℝ) ^ e) ^ δ := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have w462571 : ((p : ℝ) ^ e) ^ δ = ((p : ℝ) ^ δ) ^ e := by
    rw [← Real.rpow_natCast_mul hp0, ← Real.rpow_mul_natCast hp0, mul_comm]
  rw [w462571]
  split_ifs with h
  · calc (e + 1 : ℝ) ≤ max 1 (1 / ((2 : ℝ) ^ δ - 1)) * ((2 : ℝ) ^ δ) ^ e :=
          w807105 (Real.one_lt_rpow (by norm_num) hδ) e
      _ ≤ max 1 (1 / ((2 : ℝ) ^ δ - 1)) * ((p : ℝ) ^ δ) ^ e := by
          have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          gcongr
  · replace h := not_lt.mp h
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      have hle : (2 : ℝ) ^ (1 / δ) ≤ p := le_trans (Nat.le_ceil _) (by exact_mod_cast h)
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hle hδ.le
    have he : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
    calc (e + 1 : ℝ) ≤ 2 ^ e := by exact_mod_cast he
      _ ≤ ((p : ℝ) ^ δ) ^ e := pow_le_pow_left₀ (by norm_num) h2 e
      _ = 1 * ((p : ℝ) ^ δ) ^ e := (one_mul _).symm

private lemma w752719 {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 1 ≤ m) :
    (m.divisors.card : ℝ) ≤
      max 1 (1 / ((2 : ℝ) ^ δ - 1)) ^ ⌈(2 : ℝ) ^ (1 / δ)⌉₊ * (m : ℝ) ^ δ := by
  have hn : 0 < m := hm
  have hK : (1 : ℝ) ≤ max 1 (1 / ((2 : ℝ) ^ δ - 1)) := le_max_left _ _
  have hn' : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast
    rfl
  rw [Nat.card_divisors hn.ne', hn', ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
  push_cast
  calc ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ m.primeFactors,
          ((if p < ⌈(2 : ℝ) ^ (1 / δ)⌉₊ then max 1 (1 / ((2 : ℝ) ^ δ - 1)) else 1) *
            ((p : ℝ) ^ m.factorization p) ^ δ) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity)
          (fun p hp => w891139 hδ (Nat.prime_of_mem_primeFactors hp) _)
    _ = (∏ p ∈ m.primeFactors,
          (if p < ⌈(2 : ℝ) ^ (1 / δ)⌉₊ then max 1 (1 / ((2 : ℝ) ^ δ - 1)) else 1)) *
          ∏ p ∈ m.primeFactors, ((p : ℝ) ^ m.factorization p) ^ δ := Finset.prod_mul_distrib
    _ ≤ max 1 (1 / ((2 : ℝ) ^ δ - 1)) ^ ⌈(2 : ℝ) ^ (1 / δ)⌉₊ *
          ∏ p ∈ m.primeFactors, ((p : ℝ) ^ m.factorization p) ^ δ := by
        gcongr
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        refine pow_le_pow_right₀ hK ?_
        calc (m.primeFactors.filter (· < ⌈(2 : ℝ) ^ (1 / δ)⌉₊)).card
            ≤ (Finset.range ⌈(2 : ℝ) ^ (1 / δ)⌉₊).card :=
              Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          _ = ⌈(2 : ℝ) ^ (1 / δ)⌉₊ := Finset.card_range _

private lemma w230597 (n : ℕ) :
    max 1 (1 / ((2 : ℝ) ^ (1 / ((n : ℝ) + 1)) - 1)) ≤ 2 * ((n : ℝ) + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set δ : ℝ := 1 / ((n : ℝ) + 1) with w930953
  have hδ : 0 < δ := by positivity
  have w463900 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h2 : 1 + δ / 2 ≤ (2 : ℝ) ^ δ := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have := Real.add_one_le_exp (Real.log 2 * δ)
    nlinarith [mul_pos (sub_pos.mpr w463900) hδ]
  have hpos : 0 < (2 : ℝ) ^ δ - 1 := by linarith
  refine max_le (by linarith) ?_
  rw [div_le_iff₀ hpos]
  have w728137 : 2 * ((n : ℝ) + 1) * (δ / 2) = 1 := by
    rw [w930953]
    field_simp
  calc (1 : ℝ) = 2 * ((n : ℝ) + 1) * (δ / 2) := w728137.symm
    _ ≤ 2 * ((n : ℝ) + 1) * ((2 : ℝ) ^ δ - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma w692281 (n : ℕ) :
    ⌈(2 : ℝ) ^ (1 / (1 / ((n : ℝ) + 1)))⌉₊ = 2 ^ (n + 1) := by
  rw [one_div_one_div]
  have h : (2 : ℝ) ^ ((n : ℝ) + 1) = ((2 ^ (n + 1) : ℕ) : ℝ) := by
    rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    push_cast
    ring
  rw [h, Nat.ceil_natCast]

theorem w988500 : w825918 := by
  intro n m hm
  have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  refine (w752719 hδ hm).trans ?_
  rw [w692281 n]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simp only [w124985]
  push_cast
  exact pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
    (w230597 n) _

end w387988
