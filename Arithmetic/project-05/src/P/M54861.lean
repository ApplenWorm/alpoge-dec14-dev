module
public import P.M99394

@[expose] public section

namespace w387988

open w351061 Polynomial

def w851152 (k c : ℕ) : ℕ := (k ^ k * c) ^ 4

theorem w114591 (k : ℕ) : Monotone (w851152 k) := fun _ _ h =>
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 4

private lemma w858444 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem w738832 : Primrec₂ w851152 :=
  w858444.comp (Primrec.nat_mul.comp (w858444.comp Primrec.fst Primrec.fst) Primrec.snd)
    (Primrec.const 4)

private lemma w714990 (y : ℕ) {l : ℕ} (hl : l ≠ 0) : w856042 (y ^ l) = w856042 y := by
  unfold w856042
  rw [Nat.primeFactors_pow y hl]

private lemma w799737 {y : ℕ} (hy : 0 < y) : w856042 y ≤ y :=
  Nat.le_of_dvd hy (Nat.prod_primeFactors_dvd y)

private lemma w422045 (n d k : ℕ) : w674551 n d k ≤ (k * max n d) ^ k := by
  unfold w674551
  calc ∏ i ∈ Finset.range k, (n + i * d) ≤ (k * max n d) ^ (Finset.range k).card := by
        apply Finset.prod_le_pow_card
        intro i hi
        rw [Finset.mem_range] at hi
        calc n + i * d ≤ max n d + i * max n d :=
              add_le_add (le_max_left _ _) (Nat.mul_le_mul_left i (le_max_right _ _))
          _ = (i + 1) * max n d := by ring
          _ ≤ k * max n d := Nat.mul_le_mul_right _ hi
    _ = (k * max n d) ^ k := by rw [Finset.card_range]

private lemma w691458 {n : ℕ} (d k : ℕ) (hn : 0 < n) : 0 < w674551 n d k :=
  Finset.prod_pos fun _ _ => lt_of_lt_of_le hn (Nat.le_add_right _ _)

theorem w368898 {K : ℕ → ℕ → ℕ → ℕ} (hK : w324264 K) {n d k y l : ℕ}
    (h : w572863 n d k y l) (w794563 : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ w851152 k (K k (k ^ k) 3) ∧ d ≤ w851152 k (K k (k ^ k) 3) := by
  set c : ℕ := K k (k ^ k) 3 with w839225
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, m = max n d := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := le_trans hn ((le_max_left n d).trans_eq hm.symm)
  have w944736 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have w155656 : (0 : ℝ) < m := by linarith
  have w633280 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have w308160 : l ≠ 0 := by omega
  have w578897 : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have w800715 := w061156 hK k 3 (s := Finset.range k) subset_rfl hn hnd
  rw [Finset.card_range] at w800715
  have w728137 : (∏ t ∈ Finset.range k, (n + t * d)) = y ^ l := hy
  rw [w728137, w714990 y w308160, ← Nat.cast_max, ← hm, ← w839225] at w800715
  have w341115 : (1 : ℝ) / ((3 : ℕ) + 1) = 1 / 4 := by norm_num
  rw [w341115] at w800715
  have hypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · have := w691458 d k hn
      rw [hy, h0, zero_pow w308160] at this
      exact absurd this (lt_irrefl 0)
    · exact h0
  have hyR : (w856042 y : ℝ) ≤ y := by exact_mod_cast w799737 hypos
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have w852618 : y ^ l ≤ (k * m) ^ k := by rw [← hy, hm]; exact w422045 n d k
  have w696945 : (y : ℝ) ^ l ≤ ((k : ℝ) * m) ^ k := by exact_mod_cast w852618
  have w593853 : (y : ℝ) ≤ ((k : ℝ) * m) ^ ((k : ℝ) / l) := by
    calc (y : ℝ) = ((y : ℝ) ^ l) ^ ((l : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (Nat.cast_nonneg y) w308160).symm
      _ ≤ (((k : ℝ) * m) ^ k) ^ ((l : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) w696945 (by positivity)
      _ = ((k : ℝ) * m) ^ ((k : ℝ) / l) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv]
  have w908642 : (k : ℝ) / l ≤ k := div_le_self (Nat.cast_nonneg k) (by linarith)
  have w354342 : (1 : ℝ) / 4 ≤ (k : ℝ) - 2 - 1 / 4 - k / l := by
    rcases w794563 with h5 | ⟨h4, h3⟩
    · have w517533 : (5 : ℝ) ≤ k := by exact_mod_cast h5
      have : (k : ℝ) / l ≤ k / 2 :=     div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) w633280
      linarith
    · have w040433 : (3 : ℝ) ≤ l := by exact_mod_cast h3
      have w251704 : (k : ℝ) = 4 := by exact_mod_cast h4
      have : (k : ℝ) / l ≤ k / 3 :=     div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) w040433
      rw [w251704] at this ⊢
      linarith
  have hchain : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := by
    calc (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ c * w856042 y := w800715
      _ ≤ c * y := mul_le_mul_of_nonneg_left hyR hc0
      _ ≤ c * ((k : ℝ) * m) ^ ((k : ℝ) / l) := mul_le_mul_of_nonneg_left w593853 hc0
      _ = c * ((k : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) / l)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ c * ((k : ℝ) ^ (k : ℝ) * (m : ℝ) ^ ((k : ℝ) / l)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le w578897 w908642) (by positivity)) hc0
      _ = (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := by rw [Real.rpow_natCast]; ring
  have hsplit : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) =
      (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) := by
    rw [← Real.rpow_add w155656]
    congr 1
    ring
  have w767582 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
    Real.rpow_le_rpow_of_exponent_le w944736 w354342
  have hq : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k * c := by
    have hpos : 0 < (m : ℝ) ^ ((k : ℝ) / l) := by positivity
    have : (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((1 : ℝ) / 4) ≤
        (m : ℝ) ^ ((k : ℝ) / l) * ((k : ℝ) ^ k * c) := by
      calc (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
            mul_le_mul_of_nonneg_left w767582 hpos.le
        _ = (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) := hsplit.symm
        _ ≤ (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := hchain
        _ = (m : ℝ) ^ ((k : ℝ) / l) * ((k : ℝ) ^ k * c) := mul_comm _ _
    exact le_of_mul_le_mul_left this hpos
  have w220255 : (m : ℝ) ≤ ((k : ℝ) ^ k * c) ^ 4 := by
    have h2 : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = m := by
      rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow w155656.le (by norm_num)
    calc (m : ℝ) = ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := h2.symm
      _ ≤ ((k : ℝ) ^ k * c) ^ 4 := pow_le_pow_left₀ (by positivity) hq 4
  have w172686 : m ≤ w851152 k c := by
    unfold w851152
    exact_mod_cast w220255
  exact ⟨((le_max_left n d).trans_eq hm.symm).trans w172686, ((le_max_right n d).trans_eq hm.symm).trans w172686⟩

end w387988
