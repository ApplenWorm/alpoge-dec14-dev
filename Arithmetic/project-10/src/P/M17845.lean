module

public import P.M38247

@[expose] public section

namespace w387988.w007212

open w387988.w304991

private theorem w449305 (A B : ℤ) : 1 ≤ w825106 A B := by
  refine Nat.succ_le_of_lt (Finset.prod_pos fun p hp => ?_)
  have := Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  split_ifs <;> positivity

private theorem w306957 (A B : ℤ) :
    (w160820 A B).natAbs ≤ 31 * w326043 A B := by
  have h := Int.natAbs_add_le (4 * A ^ 3) (27 * B ^ 2)
  norm_num [Int.natAbs_mul, Int.natAbs_pow] at h
  have h₁ := le_max_left (A.natAbs ^ 3) (B.natAbs ^ 2)
  have h₂ := le_max_right (A.natAbs ^ 3) (B.natAbs ^ 2)
  rw [w160820, w326043]
  linarith

private theorem w579133 {T : ℝ} {k : ℕ} (hk : k ≠ 0) (hT : 0 < T)
    (w630199 : T ≤ 2 ^ k) : 1 / 2 ≤ T ^ (-(1 : ℝ) / k) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  calc (1 : ℝ) / 2 = ((2 : ℝ) ^ k) ^ (-(1 : ℝ) / k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hk',
          Real.rpow_neg_one, one_div]
    _ ≤ T ^ (-(1 : ℝ) / k) :=
        Real.rpow_le_rpow_of_nonpos hT w630199 (div_nonpos_of_nonpos_of_nonneg (by norm_num)
          (Nat.cast_nonneg k))

private theorem w267610 (hfac : w816764) {X s : ℝ} (hX : 0 ≤ X)
    (hs : 0 < s) {A B : ℤ} (w418967 : w102580 A B) (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : w160820 A B ≠ 0) (hN : (w825106 A B : ℝ) ≤ X)
    (w679712 : X / s < w825106 A B) (w513829 : s ^ 2 < w397755 A B) :
    w706682 X (X * s / 31) A B := by
  refine ⟨w418967, hA, hB, hD, hN, ?_⟩
  have w728137 : (w825106 A B : ℝ) * w397755 A B = (w160820 A B).natAbs := by
    exact_mod_cast (hfac A B hD).1
  have w244452 : ((w160820 A B).natAbs : ℝ) ≤ 31 * w326043 A B := by
    exact_mod_cast w306957 A B
  have hXs : X * s = X / s * s ^ 2 := by field_simp
  have hlt : X * s < (w825106 A B : ℝ) * w397755 A B :=
    hXs ▸ mul_lt_mul'' w679712 w513829 (by positivity) (by positivity)
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem w685414 : w926035 := by
  intro hfac w857992 C₁ C₂ w240261 w459568 n X T hX hT S hS
  have w966046 : 0 < X := by linarith
  have he : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hax : 0 ≤ (w096023 n : ℝ) * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) := by positivity
  have hC₁ : 0 ≤ (C₁ n : ℝ) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12) := by
    positivity
  have hC₂ : 0 ≤ (C₂ n : ℝ) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by positivity
  by_cases w216720 : T ≤ 4096
  · have hc : 1 / 2 ≤ T ^ (-(1 : ℝ) / 12) := by
      exact_mod_cast w579133 (k := 12) (by norm_num) hT (by norm_num [w216720])
    have h := w459568 n X hX S fun q hq => ⟨(hS q hq).1, (hS q hq).2.1, (hS q hq).2.2.1⟩
    nlinarith [mul_le_mul_of_nonneg_left hc hC₂]
  push Not at w216720
  have hs : (64 : ℝ) < √T := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; linarith)
  have hs0 : 0 < √T := by linarith
  have w941848 : √T ^ (-(1 : ℝ) / 6) = T ^ (-(1 : ℝ) / 12) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]
    norm_num
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun q : ℤ × ℤ => q.1 = 0 ∨ q.2 = 0)
  have w348997 := Finset.card_filter_add_card_filter_not
    (s := S.filter fun q : ℤ × ℤ => ¬ (q.1 = 0 ∨ q.2 = 0))
    (fun q : ℤ × ℤ => (w825106 q.1 q.2 : ℝ) ≤ X / √T)
  set S₀ := S.filter fun q : ℤ × ℤ => q.1 = 0 ∨ q.2 = 0
  set R := S.filter fun q : ℤ × ℤ => ¬ (q.1 = 0 ∨ q.2 = 0)
  set S₁ := R.filter fun q : ℤ × ℤ => (w825106 q.1 q.2 : ℝ) ≤ X / √T
  set S₂ := R.filter fun q : ℤ × ℤ => ¬ (w825106 q.1 q.2 : ℝ) ≤ X / √T
  have hcard : (S.card : ℝ) = S₀.card + S₁.card + S₂.card := by
    exact_mod_cast (by omega : S.card = S₀.card + S₁.card + S₂.card)
  have h₀ := w857992 n X hX S₀ fun q hq => by
    obtain ⟨w569101, hq⟩ := Finset.mem_filter.mp hq
    exact ⟨(hS q w569101).1, hq, (hS q w569101).2.1, (hS q w569101).2.2.1⟩
  have h₁ : (S₁.card : ℝ) ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
      T ^ (-(1 : ℝ) / 12) := by
    by_cases hXs : 1 ≤ X / √T
    · calc (S₁.card : ℝ) ≤ C₂ n * (X / √T) ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) :=
            w459568 n (X / √T) hXs S₁ fun q hq => by
              obtain ⟨w255358, hq⟩ := Finset.mem_filter.mp hq
              have hq' := hS q (Finset.mem_filter.mp w255358).1
              exact ⟨hq'.1, hq'.2.1, hq⟩
        _ = C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
              √T ^ (-((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))) := by
            rw [Real.rpow_neg hs0.le, Real.div_rpow w966046.le hs0.le, div_eq_mul_inv, mul_assoc]
        _ ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * √T ^ (-(1 : ℝ) / 6) := by
            gcongr
            exacts [by linarith, by linarith]
        _ = _ := by rw [w941848]
    · push Not at hXs
      have hempty : S₁ = ∅ := Finset.filter_eq_empty_iff.mpr fun q _ hq => by
        have : (1 : ℝ) ≤ w825106 q.1 q.2 := by
          exact_mod_cast w449305 q.1 q.2
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have h₂ : (S₂.card : ℝ) ≤ 2 * C₁ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
      T ^ (-(1 : ℝ) / 12) := by
    have w512847 : 1 ≤ X * √T / 31 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    have h31 : 1 / 2 ≤ (31 : ℝ) ^ (-(1 : ℝ) / 6) := by
      exact_mod_cast w579133 (k := 6) (by norm_num) (by norm_num) (by norm_num)
    have hXe : X ^ (1 + 1 / ((n : ℝ) + 1)) * X ^ (-(1 : ℝ) / 6) =
        X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add w966046]
      ring_nf
    calc (S₂.card : ℝ) ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (X * √T / 31) ^ (-(1 : ℝ) / 6) :=
          w240261 n X _ hX w512847 S₂ fun q hq => by
            obtain ⟨w255358, w679712⟩ := Finset.mem_filter.mp hq
            obtain ⟨w569101, hax⟩ := Finset.mem_filter.mp w255358
            obtain ⟨w418967, hD, hN, w513829⟩ := hS q w569101
            push Not at hax w679712
            exact w267610 hfac w966046.le hs0 w418967 hax.1 hax.2 hD hN w679712
              (by rwa [Real.sq_sqrt hT.le])
      _ = C₁ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12) /
            31 ^ (-(1 : ℝ) / 6) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow w966046.le hs0.le, w941848,
            ← hXe]
          ring
      _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h31 hC₁]
  rw [hcard]
  nlinarith

end w387988.w007212
