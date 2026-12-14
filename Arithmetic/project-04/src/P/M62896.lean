module

public import P.M45620

@[expose] public section

namespace w387988.w593100

open w351061 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma w356466 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    w698702 v x < 0 ↔ 1 < v.valuation F x := by
  by_cases hx : v.valuation F x = 0
  · simp [w698702, hx]
  · rw [w698702, neg_lt_zero, WithZero.lt_log_iff_exp_lt hx, WithZero.exp_zero]

private lemma w565938 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ w698702 v (6 : F) := by
  have h : v.valuation F (6 : F) ≤ 1 := by
    exact_mod_cast v.valuation_le_one (K := F) (6 : 𝓞 F)
  rw [w698702, neg_nonneg]
  by_cases h0 : v.valuation F (6 : F) = 0
  · simp [h0]
  · rwa [WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

private lemma w898346 {p : ℕ} (hp : p.Prime) {o r s : ℤ} (hs : 0 ≤ s)
    (h₀ : 0 ≤ o → r ≤ 12 * (p - 1) * s)
    (h₁ : o < 0 → r ≤ (p - 1) * o ∨ p * r = -(p - 1) * o) :
    (p + 1) * (if o < 0 then 1 else 0) ≤ 2 * max (-o) 0 - r + 12 * (p - 1) * s := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have h12 : 0 ≤ 12 * ((p : ℤ) - 1) * s := mul_nonneg (by linarith) hs
  split_ifs with ho
  · rw [max_eq_left (by omega)]
    rcases h₁ ho with h | h
    · nlinarith
    · have hcop : IsCoprime (p : ℤ) (p - 1) := ⟨1, -1, by ring⟩
      obtain ⟨m, hm⟩ : (p : ℤ) ∣ -o := hcop.dvd_of_dvd_mul_left ⟨r, by linarith⟩
      have hr : r = (p - 1) * m := by
        refine mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) ?_
        rw [h, neg_mul, ← mul_neg, hm]
        ring
      have hm1 : 1 ≤ m := by nlinarith
      rw [hm, hr]
      nlinarith
  · rw [max_eq_right (by omega)]
    linarith [h₀ (by omega)]
private lemma w004103 (hsum : w043450) {B : ℝ} {p : ℕ} {j ρ : F}
    (hp : p.Prime) (hρ : ρ ≠ 0) (w472461 : ∀ w, w005837 p j ρ w)
    (w246726 : ∀ σ : F →+* ℂ, 1 ≤ B * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) :
    w280357 j ≤ 2 / (p + 1) * ht j + (|log B| + 12 + 12 * log 6) := by
  obtain ⟨w316654, -, w190862⟩ := hsum F j
  obtain ⟨w475551, w602055, -⟩ := hsum F ρ
  obtain ⟨w263374, w160334, -⟩ := hsum F 6
  have w160334 := w160334 (by norm_num)
  have w602055 := w602055 hρ
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hL : ∀ v, 0 ≤ L v := fun v => Real.log_natCast_nonneg _
  set S := ((w316654.union w475551).union w263374).toFinset
  have hS : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ,
      (∀ v, f v ≠ 0 → w698702 v j ≠ 0 ∨ w698702 v ρ ≠ 0 ∨ w698702 v (6 : F) ≠ 0) →
      ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f hf =>
    finsum_eq_sum_of_support_subset f fun v w573381 => by
      simp only [S, Set.Finite.coe_toFinset, Set.mem_union, Function.mem_support]
      rcases hf v w573381 with h | h | h <;> tauto
  have w083272 : ∑ᶠ (v) (_ : 1 < v.valuation F j), L v =
      ∑ v ∈ S, if w698702 v j < 0 then L v else 0 := by
    simp_rw [finsum_eq_if, ← w356466]
    refine hS _ fun v w573381 => Or.inl ?_
    split_ifs at w573381 with h
    · exact h.ne
    · exact absurd rfl w573381
  have w342383 : ∑ᶠ v, max (-(w698702 v j : ℝ)) 0 * L v = ∑ v ∈ S, max (-(w698702 v j : ℝ)) 0 * L v :=
    hS _ fun v w573381 => Or.inl fun h => w573381 (by simp [h])
  have w412166 : ∑ᶠ v, (w698702 v ρ : ℝ) * L v = ∑ v ∈ S, (w698702 v ρ : ℝ) * L v :=
    hS _ fun v w573381 => Or.inr (Or.inl fun h => w573381 (by simp [h]))
  have w977773 : ∑ᶠ v, (w698702 v (6 : F) : ℝ) * L v = ∑ v ∈ S, (w698702 v (6 : F) : ℝ) * L v :=
    hS _ fun v w573381 => Or.inr (Or.inr fun h => w573381 (by simp [h]))
  have w167635 : ∀ v, ((p : ℝ) + 1) * (if w698702 v j < 0 then L v else 0) ≤
      2 * (max (-(w698702 v j : ℝ)) 0 * L v) - (w698702 v ρ : ℝ) * L v +
        12 * (p - 1) * ((w698702 v (6 : F) : ℝ) * L v) := by
    intro v
    have hz := Int.cast_le (R := ℝ).2 (w898346 hp (w565938 v) (w472461 v).1 (w472461 v).2)
    push_cast at hz
    have := mul_le_mul_of_nonneg_right hz (hL v)
    split_ifs at this ⊢ <;> linarith
  have key := Finset.sum_le_sum fun v (_ : v ∈ S) => w167635 v
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← w083272, ← w342383, ← w412166, ← w977773, w160334, w602055] at key
  set d : ℝ := (finrank ℚ F : ℝ) with w760176
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  have hcard : ∀ c : ℝ, ∑ _σ : F →+* ℂ, c = d * c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
  have w911673 : ∑ σ : F →+* ℂ, log ‖σ 6‖ = d * log 6 := by
    rw [← hcard]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_ofNat]
    norm_num
  have hσ : ∀ σ : F →+* ℂ, -log ‖σ ρ‖ ≤ log B + 12 * log p + log (max 1 ‖σ j‖) := by
    intro σ
    have hn : 0 < ‖σ ρ‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hρ)
    have hM : 0 < max 1 ‖σ j‖ := lt_max_of_lt_left one_pos
    have hpp : (0 : ℝ) < (p : ℝ) ^ 12 := pow_pos (Nat.cast_pos.2 hp.pos) 12
    have hX : 0 < (p : ℝ) ^ 12 * (max 1 ‖σ j‖ * ‖σ ρ‖) := mul_pos hpp (mul_pos hM hn)
    have h1 : 1 ≤ B * ((p : ℝ) ^ 12 * (max 1 ‖σ j‖ * ‖σ ρ‖)) := by
      simpa only [mul_assoc] using w246726 σ
    have hB : 0 < B := (pos_iff_pos_of_mul_pos (one_pos.trans_le h1)).2 hX
    have w463900 := Real.log_le_log one_pos h1
    rw [Real.log_one, Real.log_mul hB.ne' hX.ne', Real.log_mul hpp.ne' (mul_pos hM hn).ne',
      Real.log_mul hM.ne' hn.ne', Real.log_pow] at w463900
    push_cast at w463900
    linarith
  have w833284 : -∑ σ : F →+* ℂ, log ‖σ ρ‖ ≤
      d * (log B + 12 * log p) + ∑ σ : F →+* ℂ, log (max 1 ‖σ j‖) := by
    rw [← Finset.sum_neg_distrib, ← hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => by linarith [hσ σ]
  have w067073 : 0 ≤ ∑ σ : F →+* ℂ, log (max 1 ‖σ j‖) :=
    Finset.sum_nonneg fun σ _ => Real.log_nonneg (le_max_left _ _)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have w800614 : log p ≤ p - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have w137266 : 0 ≤ log (6 : ℝ) := Real.log_nonneg (by norm_num)
  have hK : log B + 12 * log p + 12 * (p - 1) * log 6 ≤
      (p + 1) * (|log B| + 12 + 12 * log 6) := by
    nlinarith [le_abs_self (log B), abs_nonneg (log B)]
  have w041014 := mul_le_mul_of_nonneg_left hK hd.le
  rw [w911673] at key
  rw [w280357, ht, ← w760176, div_le_iff₀ hd]
  have hsplit : (2 / ((p : ℝ) + 1) * (Height.logHeight₁ j / d) + (|log B| + 12 + 12 * log 6)) *
      d = (2 * Height.logHeight₁ j + d * ((p + 1) * (|log B| + 12 + 12 * log 6))) / (p + 1) := by
    field_simp
  rw [hsplit, le_div_iff₀ (by positivity)]
  nlinarith

private lemma w007676 :
    |log (w719786 : ℝ)| + 12 + 12 * log 6 ≤ w452801 := by
  have w619322 : log (w719786 : ℝ) = 62 * log 2 := by
    rw [w719786, Nat.cast_pow, Real.log_pow]
    norm_num
  have w911673 : log ((6 : ℝ) ^ 12) ≤ log ((2 : ℝ) ^ 32) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at w911673
  have h2 := Real.log_two_lt_d9
  rw [w619322, abs_of_pos (by positivity), w452801]
  push_cast at w911673 ⊢
  linarith

theorem w822732 : w112645 := by
  intro hsum F _ _ p j ρ hp _ hρ w472461 w246726
  refine (w004103 hsum hp hρ w472461 w246726).trans ?_
  gcongr
  exact w007676

end w387988.w593100
