module
public import P.M92472

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988 w439130.w409989

namespace w413266

private lemma v561332 {p n n' : ℕ} (hn : 1 ≤ n) (h : w825055 p n)
    (h' : w825055 p n') (hle : n ≤ n') : n = n' := by
  by_contra w713276
  exact h'.2.2.2 n hn (lt_of_le_of_ne hle w713276) h.2.1

private lemma w283412 {p n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (h : w825055 p n) (h' : w825055 p n') : n = n' := by
  rcases le_total n n' with hle | hle
  · exact v561332 hn h h' hle
  · exact (v561332 hn' h' h hle).symm

private lemma w080551 : 1 < (1 + Real.sqrt 5) / 2 ∧ (1 + Real.sqrt 5) / 2 ≤ 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma w395115 :
    0 < Real.log ((1 + Real.sqrt 5) / 2) ∧ Real.log ((1 + Real.sqrt 5) / 2) ≤ 1 := by
  obtain ⟨h1, h2⟩ := w080551
  refine ⟨Real.log_pos h1, ?_⟩
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + Real.sqrt 5) / 2)
  linarith

private lemma v669556 {X N : ℕ}
    (hW : ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → w825055 p n →
      ¬ p ^ 2 ∣ Nat.fib (w467014 p))
    (hG : w229696) (hN : ((1 + Real.sqrt 5) / 2) ^ N ≤ (X : ℝ)) :
    {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ w825055 p n}.ncard ≤
      {p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (w467014 p)}.ncard := by
  classical
  let f : ℕ → ℕ := fun n =>
    if h : ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ w825055 p n then h.choose else 0
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ ((Set.finite_Iic X).subset fun p hp => hp.1)
  · rintro n ⟨hn1, hnN, hex⟩
    have hf : f n = hex.choose := dite_eq_left hex
    obtain ⟨hp2, w729210, hpe⟩ := hex.choose_spec
    rw [hf]
    refine ⟨?_, hpe.1, w729210, hW _ _ hp2 w729210 hpe⟩
    have hle : hex.choose ≤ Nat.fib n := Nat.le_of_dvd (Nat.fib_pos.mpr hn1) hpe.2.1
    have w423081 : (Nat.fib n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n := (hG n hn1).2
    have w462571 : ((1 + Real.sqrt 5) / 2) ^ n ≤ ((1 + Real.sqrt 5) / 2) ^ N :=
      pow_le_pow_right₀ w080551.1.le hnN
    have hcast : (hex.choose : ℝ) ≤ Nat.fib n := by exact_mod_cast hle
    exact_mod_cast (show (hex.choose : ℝ) ≤ X by linarith)
  · rintro n ⟨hn1, -, hex⟩ n' ⟨w258206, -, hex'⟩ heq
    have hf : f n = hex.choose := dite_eq_left hex
    have hf' : f n' = hex'.choose := dite_eq_left hex'
    have hpe := hex.choose_spec.2.2
    have w337087 := hex'.choose_spec.2.2
    rw [hf, hf'] at heq
    rw [heq] at hpe
    exact w283412 hn1 w258206 hpe w337087

end w413266

open w413266 in
theorem w175736 : w413266 := by
  intro N₀ w725415 hW hG X hX
  obtain ⟨hφ1, hφ2⟩ := w080551
  obtain ⟨w463900, w502370⟩ := w395115
  have w978978 : (2 : ℝ) ^ (N₀ + 2) ≤ X := by exact_mod_cast hX
  have w437185 : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) w978978
  have hX1 : (1 : ℝ) ≤ X := le_trans (one_le_pow₀ (by norm_num)) w978978
  have w345303 : 0 ≤ Real.log X := Real.log_nonneg hX1
  set L := Real.log X / Real.log ((1 + Real.sqrt 5) / 2) with hL
  have w255637 : ((N₀ + 2 : ℕ) : ℝ) ≤ L := by
    rw [hL, le_div_iff₀ w463900, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    calc ((1 + Real.sqrt 5) / 2) ^ (N₀ + 2) ≤ 2 ^ (N₀ + 2) :=
          pow_le_pow_left₀ (by linarith) hφ2 _
      _ ≤ X := w978978
  push_cast at w255637
  have w341834 : Real.log X ≤ L := by
    rw [hL, le_div_iff₀ w463900]
    nlinarith
  have w188591 : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
  have w854536 : L < ⌊L⌋₊ + 1 := Nat.lt_floor_add_one L
  have hN₀ : N₀ ≤ ⌊L⌋₊ := by
    have : (N₀ : ℝ) < ⌊L⌋₊ := by linarith
    exact_mod_cast this.le
  have w162541 : ((1 + Real.sqrt 5) / 2) ^ ⌊L⌋₊ ≤ (X : ℝ) := by
    have h1 : (⌊L⌋₊ : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) ≤ Real.log X :=
      (le_div_iff₀ w463900).mp w188591
    rw [← Real.log_pow] at h1
    exact (Real.log_le_log_iff (by positivity) w437185).mp h1
  have hle : ({n : ℕ | 1 ≤ n ∧ n ≤ ⌊L⌋₊ ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ w825055 p n}.ncard : ℝ)
      ≤ ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (w467014 p)}.ncard : ℝ) := by
    exact_mod_cast v669556 hW hG w162541
  have hc := w725415 _ hN₀
  push_cast
  linarith

end w439130.w409989.w451509
