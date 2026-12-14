import P.M83913

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v476208

variable {E : Type} [Field E] {v : AbsoluteValue E ℝ} {g : ℕ} {C : w569116 E g}

private lemma w264958 {j : ℕ} (h : w371391 j (C.f j)) : C.c j 0 = 1 := by
  simpa [w569116.c] using h.1

private lemma w105262 (hN : C.v645707) (w : ℕ) : v (C.c (2 * g) w) ≤ 1 := by
  simp only [w569116.c, hN.1, HahnSeries.coeff_single]
  split_ifs <;> simp

private lemma w586059 (w046396 : ∀ p ∈ w767092 g, v (C.c p.1 p.2) ≤ 1) {j : ℕ}
    (hj : j ∈ Set.Icc (2 * g) (4 * g + 1)) (hm : w371391 j (C.f j)) {w : ℕ}
    (hw : w ≤ (4 * g + 2) ^ 2) : v (C.c j w) ≤ 1 := by
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · rw [Nat.cast_zero, w264958 hm, map_one]
  · apply w046396 (j, (w : ℤ))
    simp only [w767092, Finset.mem_product, Finset.mem_Icc]
    exact ⟨hj, by exact_mod_cast hw0, by exact_mod_cast hw⟩

variable [CharZero E]

private lemma w261369 (w109318 : w589792) (w831082 : v425403) (w254772 : w934272) (hg : 0 < g)
    (hC : C.v225906) (w046396 : ∀ p ∈ w767092 g, v (C.c p.1 p.2) ≤ 1) {k : ℕ}
    (hk : 2 * g + k + 1 ≤ 4 * g + 1) {B : ℝ} (hB : 1 ≤ B)
    (hy : ∀ w : ℕ, v (C.c (2 * g + k) w) ≤ B ^ w) (w : ℕ) :
    (1 ≤ v ((2 * g + k : ℕ) : E) → v (C.c (2 * g + k + 1) w) ≤
        (B * 2 ^ 2 ^ ((2 * g + k) * (2 * g + k + 1) + 5)) ^ w) ∧
      (IsNonarchimedean v → v (C.c (2 * g + k + 1) w) * v ((2 * g + k : ℕ) : E) ^ (2 * w) ≤ B ^ w) := by
  have hmono := (w109318 E g C hC).2.1
  have w508645 : w371391 (2 * g + k) (C.f (2 * g + k)) := hmono _ (by omega)
  have w917482 : w371391 (2 * g + k + 1) (C.f (2 * g + k + 1)) := hmono _ (by omega)
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hcop : (2 * g + k).Coprime (2 * g + k + 1) := by simp
  obtain ⟨F, hF⟩ := (w831082 E _ _ _ _ (by omega) (by omega) hcop w508645 w917482).2.2.2 g C inferInstance hC
    (hmem _) (hmem _)
  have hab : (2 * g + k) * (2 * g + k + 1) ≤ (4 * g + 2) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  exact w254772 E v _ _ _ _ F B (by omega) (by omega) hcop w508645 w917482 hF (by linarith) hy
    (fun w hw => (w586059 w046396 ⟨by omega, by omega⟩ w917482 (hw.trans hab)).trans (one_le_pow₀ hB)) w

private lemma w372763 (w109318 : w589792) (w831082 : v425403) (w254772 : w934272) (hg : 0 < g)
    (hC : C.v225906) (hN : C.v645707) (w046396 : ∀ p ∈ w767092 g, v (C.c p.1 p.2) ≤ 1)
    (w075085 : ∀ a : ℕ, 0 < a → 1 ≤ v a) (k : ℕ) (hk : k ≤ 2 * g + 1) (w : ℕ) :
    v (C.c (2 * g + k) w) ≤ (((2 : ℝ) ^ 2 ^ (4 * g * (4 * g + 1) + 5)) ^ k) ^ w := by
  induction k generalizing w with
  | zero => simpa using w105262 hN w
  | succ k ih =>
    have hD : (1 : ℝ) ≤ 2 ^ 2 ^ (4 * g * (4 * g + 1) + 5) := one_le_pow₀ (by norm_num)
    have h := (w261369 w109318 w831082 w254772 hg hC w046396 (by omega) (one_le_pow₀ hD)
      (ih (by omega)) w).1 (w075085 _ (by omega))
    refine h.trans (pow_le_pow_left₀ (by positivity) ?_ w)
    have hab : (2 * g + k) * (2 * g + k + 1) ≤ 4 * g * (4 * g + 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [pow_succ _ k]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))) (by positivity)

private def w521317 (g k : ℕ) : ℕ := ∏ i ∈ Finset.Ico (2 * g) (2 * g + k), i

private lemma w583279 (hg : 0 < g) (k : ℕ) : w521317 g k ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  simp only [Finset.mem_Ico] at hi
  omega

private lemma w815138 (hg : 0 < g) {k : ℕ} (hk : k ≤ 2 * g + 1) : w521317 g k ∣ small g := by
  have h1 : w521317 g k ∣ (2 * g + k).factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun i hi => ?_
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  refine h1.trans (Nat.factorial_dvd_factorial ?_)
  calc 2 * g + k ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

private lemma w065522 (w109318 : w589792) (w831082 : v425403) (w254772 : w934272) (hg : 0 < g)
    (hC : C.v225906) (hN : C.v645707) (w046396 : ∀ p ∈ w767092 g, v (C.c p.1 p.2) ≤ 1)
    (hna : IsNonarchimedean v) (k : ℕ) (hk : k ≤ 2 * g + 1) (w : ℕ) :
    v (C.c (2 * g + k) w) ≤ ((v (w521317 g k : E) ^ 2)⁻¹) ^ w := by
  have hle : ∀ n : ℕ, v (n : E) ≤ 1 := fun n =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have hpos : ∀ n : ℕ, n ≠ 0 → 0 < v (n : E) := fun n hn => v.pos (Nat.cast_ne_zero.mpr hn)
  induction k generalizing w with
  | zero => simpa [w521317] using w105262 hN w
  | succ k ih =>
    have hP := hpos _ (w583279 hg k)
    have hB : (1 : ℝ) ≤ (v (w521317 g k : E) ^ 2)⁻¹ :=
      one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ (v.nonneg _) (hle _))
    have h := (w261369 w109318 w831082 w254772 hg hC w046396 (by omega) hB (ih (by omega)) w).2 hna
    have ha := hpos (2 * g + k) (by omega)
    have hsucc : w521317 g (k + 1) = w521317 g k * (2 * g + k) := by
      rw [w521317, ← add_assoc, Finset.prod_Ico_succ_top (by omega)]; rfl
    have key : (v (w521317 g (k + 1) : E) ^ 2)⁻¹ ^ w =
        (v (w521317 g k : E) ^ 2)⁻¹ ^ w * (v ((2 * g + k : ℕ) : E) ^ (2 * w))⁻¹ := by
      rw [hsucc, Nat.cast_mul, map_mul, pow_mul]
      ring
    rw [← add_assoc, key, le_mul_inv_iff₀ (by positivity)]
    exact h

theorem w460838 : w312241 := by
  intro w109318 w831082 w254772 E _ _ v g C hg hC hN w046396 j hj w
  obtain ⟨k, rfl⟩ : ∃ k, j = 2 * g + k := ⟨j - 2 * g, by have := hj.1; omega⟩
  have hk : k ≤ 2 * g + 1 := by have := hj.2; omega
  refine ⟨fun w075085 => ?_, fun hna => ?_⟩
  · refine (w372763 w109318 w831082 w254772 hg hC hN w046396 w075085 k hk w).trans
      (pow_le_pow_left₀ (by positivity) ?_ w)
    have hN2 : 2 ^ (4 * g * (4 * g + 1) + 5) * k ≤ 2 ^ (4 * g + 4) ^ 2 :=
      calc 2 ^ (4 * g * (4 * g + 1) + 5) * k ≤ 2 ^ (4 * g * (4 * g + 1) + 5) * 2 ^ (2 * g + 1) :=
            Nat.mul_le_mul_left _ (hk.trans Nat.lt_two_pow_self.le)
        _ = 2 ^ (4 * g * (4 * g + 1) + 5 + (2 * g + 1)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (4 * g + 4) ^ 2 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hN2
  · have h := w065522 w109318 w831082 w254772 hg hC hN w046396 hna k hk w
    have hP := v.pos (Nat.cast_ne_zero.mpr (w583279 hg k) : (w521317 g k : E) ≠ 0)
    have w740289 : v (small g : E) ≤ v (w521317 g k : E) := by
      obtain ⟨m, hm⟩ := w815138 hg hk
      rw [hm, Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_right (v.nonneg _)
        (IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna)
    rw [inv_pow, ← pow_mul] at h
    calc v (C.c (2 * g + k) w) * v (small g : E) ^ (2 * w)
        ≤ (v (w521317 g k : E) ^ (2 * w))⁻¹ * v (w521317 g k : E) ^ (2 * w) :=
          mul_le_mul h (pow_le_pow_left₀ (v.nonneg _) w740289 _) (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)

end w439130.w705092.w541206.v476208
