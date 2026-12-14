module
public import P.M22364

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open w351061 w387988 Filter

private lemma w320632 (a : ℕ) : 0 < w856042 a :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma w981302 {a : ℕ} (ha : 0 < a) : w856042 a ≤ a :=
  Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)

private lemma w950174 (a b : ℕ) : w856042 (a * b) ≤ w856042 a * w856042 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul]; exact Nat.le_mul_of_pos_right _ (w320632 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero]; exact Nat.le_mul_of_pos_left _ (w320632 a)
  unfold w856042
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma w700358 {a : ℕ} (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) : w856042 (a ^ k) ≤ a := by
  unfold w856042
  rw [Nat.primeFactors_pow a hk]
  exact w981302 ha

private def w964264 (m : ℕ) : Fin 4 → ℤ := ![1, (m : ℤ) ^ 3, 3 * m * (m + 1), -((m : ℤ) + 1) ^ 3]

private lemma w485364 (m : ℕ) : w964264 m 0 = 1 := rfl
private lemma w960734 (m : ℕ) : w964264 m 1 = (m : ℤ) ^ 3 := rfl
private lemma w007586 (m : ℕ) : w964264 m 2 = 3 * m * (m + 1) := rfl
private lemma w634948 (m : ℕ) : w964264 m 3 = -((m : ℤ) + 1) ^ 3 := rfl

private lemma w621876 (m : ℕ) : ∑ i, w964264 m i = 0 := by
  rw [Fin.sum_univ_four, w485364, w960734, w007586, w634948]
  ring

private lemma w439173 (m : ℕ) : Finset.univ.gcd (w964264 m) = 1 := by
  have h : Finset.univ.gcd (w964264 m) ∣ 1 := by
    have := Finset.gcd_dvd (s := Finset.univ) (f := w964264 m) (Finset.mem_univ 0)
    rwa [w485364] at this
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact isUnit_of_dvd_one h

private lemma w514673 {m : ℕ} (hm : 1 ≤ m) (i : Fin 4) (hi : i ≠ 3) : 0 < w964264 m i := by
  have h0 : (0 : ℤ) < m := by exact_mod_cast hm
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 4)) = 0 from rfl, w485364]; norm_num
  · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = 1 from rfl, w960734]; exact pow_pos h0 3
  · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl, w007586]; positivity
  · exact absurd rfl hi

private lemma w702463 {m : ℕ} (hm : 1 ≤ m) (t : Finset (Fin 4)) (ht : t.Nonempty)
    (h3 : (3 : Fin 4) ∉ t) : 0 < ∑ i ∈ t, w964264 m i :=
  Finset.sum_pos (fun i hi => w514673 hm i (fun h => h3 (h ▸ hi))) ht

private lemma w173171 {m : ℕ} (hm : 1 ≤ m) :
    w387988.w820413 (w964264 m) := by
  intro s hs w905690
  by_cases h3 : (3 : Fin 4) ∈ s
  · have hc : sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact w905690 ((Finset.compl_eq_empty_iff s).mp h)
    have hpos := w702463 hm sᶜ hc (fun h => (Finset.mem_compl.mp h) h3)
    have w081924 := Finset.sum_compl_add_sum s (w964264 m)
    rw [w621876] at w081924
    intro h0
    rw [h0] at w081924
    linarith
  · exact (w702463 hm s hs h3).ne'

private lemma w203569 (m : ℕ) :
    (∏ j, w964264 m j).natAbs = 3 * m ^ 4 * (m + 1) ^ 4 := by
  have h : ∏ j, w964264 m j = -((3 * m ^ 4 * (m + 1) ^ 4 : ℕ) : ℤ) := by
    rw [Fin.prod_univ_four, w485364, w960734, w007586, w634948]
    push_cast
    ring
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]

private lemma w833606 {k : ℕ} (hk : 1 ≤ k) :
    w856042 (∏ j, w964264 (4 ^ k - 1) j).natAbs ≤ 6 * (4 ^ k - 1) := by
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 4 ^ k - 1 + 1 = 4 ^ k := by omega
  have hm0 : 0 < 4 ^ k - 1 := by omega
  have h2 : w856042 ((4 ^ k - 1 + 1) ^ 4) ≤ 2 := by
    rw [hm1, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact w700358 (by norm_num) (by positivity)
  rw [w203569]
  calc w856042 (3 * (4 ^ k - 1) ^ 4 * (4 ^ k - 1 + 1) ^ 4)
      ≤ w856042 (3 * (4 ^ k - 1) ^ 4) * w856042 ((4 ^ k - 1 + 1) ^ 4) := w950174 _ _
    _ ≤ (w856042 3 * w856042 ((4 ^ k - 1) ^ 4)) * 2 := Nat.mul_le_mul (w950174 _ _) h2
    _ ≤ (3 * (4 ^ k - 1)) * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (w981302 (by norm_num))
          (w700358 hm0 (by norm_num)))
    _ = 6 * (4 ^ k - 1) := by ring

theorem w111550 : w937159 := by
  intro κ C hκ hN
  set κ' := max κ 0
  set C' := max C 1
  have hδ : 0 < 3 - κ' := by
    have := max_lt hκ (by norm_num : (0 : ℝ) < 3)
    linarith
  have w103511 : Tendsto (fun k : ℕ => ((4 ^ k - 1 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have : k < 4 ^ k := Nat.lt_pow_self (by norm_num : 1 < 4)
    exact_mod_cast (by omega : k ≤ 4 ^ k - 1)
  obtain ⟨k, w578897, w619423⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hδ).comp w103511).eventually_gt_atTop (C' * 6 ^ κ'))).exists
  simp only [Function.comp_apply] at w619423
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 1 ≤ 4 ^ k - 1 := by omega
  have w062432 := w833606 w578897
  have h := hN (w964264 (4 ^ k - 1)) (w621876 _) (w439173 _)
    (w173171 hm1) 1
  rw [w960734] at h
  set m := 4 ^ k - 1
  set R : ℝ := (w856042 (∏ j, w964264 m j).natAbs : ℝ) with hR
  have hx0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact Nat.one_le_cast.mpr (w320632 _)
  have w540849 : R ≤ 6 * (m : ℝ) := by rw [hR]; exact_mod_cast w062432
  have w821773 : (1 : ℝ) ≤ C' := le_max_right _ _
  have habs : |(((m : ℤ) ^ 3 : ℤ) : ℝ)| = (m : ℝ) ^ 3 := by
    push_cast
    exact abs_of_nonneg (by positivity)
  rw [habs] at h
  have e1 : R ^ κ ≤ R ^ κ' := Real.rpow_le_rpow_of_exponent_le hR1 (le_max_left _ _)
  have e2 : R ^ κ' ≤ (6 * (m : ℝ)) ^ κ' := Real.rpow_le_rpow (by linarith) w540849 (le_max_right _ _)
  have w694113 : (6 * (m : ℝ)) ^ κ' = 6 ^ κ' * (m : ℝ) ^ κ' := Real.mul_rpow (by norm_num) hx0.le
  have w033666 : C * R ^ κ ≤ C' * R ^ κ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  have w574061 : (m : ℝ) ^ 3 = (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' := by
    rw [← Real.rpow_add hx0, sub_add_cancel, ← Real.rpow_natCast]
    norm_num
  have hpos : 0 < (m : ℝ) ^ κ' := Real.rpow_pos_of_pos hx0 _
  have key : (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' ≤ (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by
    calc (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' = (m : ℝ) ^ 3 := w574061.symm
      _ ≤ C * R ^ κ := h
      _ ≤ C' * R ^ κ := w033666
      _ ≤ C' * R ^ κ' := mul_le_mul_of_nonneg_left e1 (by linarith)
      _ ≤ C' * ((6 * (m : ℝ)) ^ κ') := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by rw [w694113]; ring
  have := le_of_mul_le_mul_right key hpos
  linarith

end w439130.v447140.v804606
