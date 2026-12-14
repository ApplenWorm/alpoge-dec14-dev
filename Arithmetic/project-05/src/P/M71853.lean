module
public import P.M22568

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
  have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have w462571 : ((p : ℝ) ^ e) ^ δ = ((p : ℝ) ^ δ) ^ e := by
    rw [← Real.rpow_natCast_mul hp0, ← Real.rpow_mul_natCast hp0, mul_comm]
  rw [w462571]
  split_ifs with h
  · calc (e + 1 : ℝ) ≤ max 1 (1 / ((2 : ℝ) ^ δ - 1)) * ((2 : ℝ) ^ δ) ^ e :=
          w807105 (Real.one_lt_rpow (by norm_num) hδ) e
      _ ≤ max 1 (1 / ((2 : ℝ) ^ δ - 1)) * ((p : ℝ) ^ δ) ^ e := by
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

theorem w905681 : w878810 := by
  intro δ hδ
  refine ⟨max 1 (1 / ((2 : ℝ) ^ δ - 1)) ^ ⌈(2 : ℝ) ^ (1 / δ)⌉₊, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow hδ.ne']
  have hK : (1 : ℝ) ≤ max 1 (1 / ((2 : ℝ) ^ δ - 1)) := le_max_left _ _
  have hn' : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast
    rfl
  rw [Nat.card_divisors hn.ne', hn', ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
  push_cast
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors,
          ((if p < ⌈(2 : ℝ) ^ (1 / δ)⌉₊ then max 1 (1 / ((2 : ℝ) ^ δ - 1)) else 1) *
            ((p : ℝ) ^ n.factorization p) ^ δ) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity)
          (fun p hp => w891139 hδ (Nat.prime_of_mem_primeFactors hp) _)
    _ = (∏ p ∈ n.primeFactors,
          (if p < ⌈(2 : ℝ) ^ (1 / δ)⌉₊ then max 1 (1 / ((2 : ℝ) ^ δ - 1)) else 1)) *
          ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ δ := Finset.prod_mul_distrib
    _ ≤ max 1 (1 / ((2 : ℝ) ^ δ - 1)) ^ ⌈(2 : ℝ) ^ (1 / δ)⌉₊ *
          ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ δ := by
        gcongr
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        refine pow_le_pow_right₀ hK ?_
        calc (n.primeFactors.filter (· < ⌈(2 : ℝ) ^ (1 / δ)⌉₊)).card
            ≤ (Finset.range ⌈(2 : ℝ) ^ (1 / δ)⌉₊).card :=
              Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          _ = ⌈(2 : ℝ) ^ (1 / δ)⌉₊ := Finset.card_range _

end w387988
