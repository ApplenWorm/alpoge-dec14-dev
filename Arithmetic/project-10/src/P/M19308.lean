module

public import P.M49231

@[expose] public section

namespace w387988.w007212

open w387988.w304991

private lemma w117050 {m : ℕ} (hm : m ≠ 0) (c : ℝ) :
    w483467 m (fun _ _ => c) = c := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [w483467, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

private lemma w987558 {m : ℕ} {φ ψ : ℤ → ℤ → ℝ} (h : ∀ A B, φ A B ≤ ψ A B) :
    w483467 m φ ≤ w483467 m ψ := by
  unfold w483467
  gcongr with a _ b _
  exact h _ _

private lemma w894109 {m : ℕ} {φ : ℤ → ℤ → ℝ} (h : ∀ A B, 0 ≤ φ A B) :
    0 ≤ w483467 m φ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _ _) (by positivity)

private lemma w544091 (m : ℕ) (c : ℝ) (φ : ℤ → ℤ → ℝ) :
    w483467 m (fun A B => c * φ A B) = c * w483467 m φ := by
  simp only [w483467, ← Finset.mul_sum, mul_div_assoc]

private lemma w414573 (P : Prop) : 0 ≤ w869347 P := by
  unfold w869347
  split_ifs <;> norm_num

private lemma w657918 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    w571709 f (p ^ e) = w483467 (p ^ (6 * e)) fun A B =>
      (w996587 p e A B : ℝ) * w121017 f p e A B ^ ((5 : ℝ) / 6) := by
  have w997474 (A B : ℤ) : w824164 (p ^ e) A B = w996587 p e A B := by
    rw [w824164, hp.factorization_pow, Finsupp.prod_single_index]
    simp [w996587]
  have w269974 (A B : ℤ) : w828620 f (p ^ e) A B = w121017 f p e A B := by
    rw [w828620, hp.factorization_pow, Finsupp.prod_single_index]
    simp [w121017]
  simp only [w571709, w997474, w269974]
  rw [show (p ^ e) ^ 6 = p ^ (6 * e) by ring]

private lemma w725662 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (w729210 : p < 5)
    (k : ℕ) (A B : ℤ) :
    (w996587 p (k + 2) A B : ℝ) * w121017 f p (k + 2) A B ^ ((5 : ℝ) / 6) =
      w869347 (w160820 A B ≠ 0 ∧ w448887 p A B ∧ w907883 p A B = k) *
        ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) := by
  have hs : w638880 p A B := Or.inl w729210
  have ht : w059455 p A B = 0 := by simp [w059455, w729210]
  have w269974 : w121017 f p (k + 2) A B = (p : ℝ) ^ k / (p : ℝ) ^ f p A B := by
    simp [w121017, w729210]
  rw [w269974, w996587, w869347, w670146, ht, Nat.sub_zero]
  split_ifs <;> first | omega | simp_all

theorem w992768 : w515511 := by
  intro hd f p hp
  have hprime : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have w729210 : p < 5 := by rcases hp with rfl | rfl <;> norm_num
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hnn (k : ℕ) (A B : ℤ) : 0 ≤ w869347 (w160820 A B ≠ 0 ∧ w448887 p A B ∧
      w907883 p A B = k) * ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) :=
    mul_nonneg (w414573 _) (by positivity)
  refine ⟨?_, fun k => ?_, fun k => ⟨w894109 (hnn k), ?_⟩, ?_⟩
  · conv_lhs => rw [← pow_one p]
    rw [w657918 f hprime]
    have h (A B : ℤ) : (w996587 p 1 A B : ℝ) * w121017 f p 1 A B ^ ((5 : ℝ) / 6) = -1 := by
      simp [w996587, w121017, w638880, w729210]
    simp only [h]
    exact w117050 (pow_ne_zero _ hprime.ne_zero) _
  · rw [w657918 f hprime, w573283]
    congr 1
    funext A B
    exact w725662 f w729210 k A B
  · have w167635 (A B : ℤ) : w869347 (w160820 A B ≠ 0 ∧ w448887 p A B ∧
          w907883 p A B = k) * ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) ≤
        ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) *
          w869347 (w448887 p A B ∧ (p : ℤ) ^ k ∣ w160820 A B) := by
      unfold w869347
      split_ifs with h1 h2
      · rw [mul_one, one_mul]
        exact Real.rpow_le_rpow (by positivity)
          (div_le_self (by positivity) (one_le_pow₀ hp1.le)) (by norm_num)
      · exact absurd ⟨h1.2.1, h1.2.2 ▸ padicValInt_dvd _⟩ h2
      · rw [zero_mul, mul_one]
        positivity
      · simp
    have w354342 : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) = (p : ℝ) ^ k * (p : ℝ) ^ (-(k : ℝ) / 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
      ring_nf
    calc w573283 f p k
        ≤ ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) * w483467 (p ^ (6 * (k + 2))) fun A B =>
            w869347 (w448887 p A B ∧ (p : ℤ) ^ k ∣ w160820 A B) := by
          rw [← w544091]
          exact w987558 w167635
      _ ≤ ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) * ((p : ℝ) ^ 12 / (p : ℝ) ^ k) := by
          gcongr
          exact hd p hp k _ (by omega)
      _ = (p : ℝ) ^ 12 * (p : ℝ) ^ (-(k : ℝ) / 6) := by
          rw [w354342]
          field_simp
  · have hm : 1 < p ^ (6 * (0 + 2)) := Nat.one_lt_pow (by norm_num) hprime.one_lt
    have h31 : w160820 1 1 = 31 := by norm_num [w160820]
    have w418967 : w448887 p 1 1 := by
      rcases hp with rfl | rfl <;> norm_num [w448887]
    have w472461 : w907883 p 1 1 = 0 := by
      rw [w907883, h31]
      exact padicValInt.eq_zero_of_not_dvd (by rcases hp with rfl | rfl <;> norm_num)
    refine div_pos (Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _ _)
      ⟨1, Finset.mem_range.2 hm, Finset.sum_pos' (fun _ _ => hnn _ _ _)
        ⟨1, Finset.mem_range.2 hm, ?_⟩⟩) (by positivity)
    have hD : w160820 1 1 ≠ 0 := by rw [h31]; norm_num
    simp only [Nat.cast_one, w869347, hD, w418967, w472461, ne_eq, not_false_eq_true, and_self,
      ↓reduceIte, one_mul]
    positivity

end w387988.w007212
