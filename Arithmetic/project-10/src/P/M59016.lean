module

public import P.M49231

@[expose] public section

namespace w387988.w007212

open w387988.w304991

private theorem w308805 {p : ℕ} (w729210 : 5 ≤ p) : ¬ (p : ℤ) ∣ 4 := fun h => by
  have h4 : p ∣ 4 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) h4
  omega

private theorem w472715 {p : ℕ} (hp : p.Prime) (w729210 : 5 ≤ p) : ¬ (p : ℤ) ∣ 27 :=
  fun h => by
    have w353514 : p ∣ 3 ^ 3 := by norm_num; exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow w353514)
    omega

private theorem w587504 {p : ℕ} (hp : p.Prime) {c A : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    {a e : ℕ} (ha : (p : ℤ) ^ a ∣ A) (ha' : ¬ (p : ℤ) ^ (a + 1) ∣ A) :
    ¬ (p : ℤ) ^ (e * a + 1) ∣ c * A ^ e := by
  obtain ⟨A', rfl⟩ := ha
  have hA' : ¬ (p : ℤ) ∣ A' := fun h => ha' (by rw [pow_succ]; exact mul_dvd_mul_left _ h)
  have w903077 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [show c * ((p : ℤ) ^ a * A') ^ e = (p : ℤ) ^ (e * a) * (c * A' ^ e) by
      rw [mul_pow, pow_mul']; ring,
    pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))]
  intro h
  rcases w903077.dvd_mul.mp h with h | h
  · exact hc h
  · exact hA' (w903077.dvd_of_dvd_pow h)

private theorem w338302 (q X : ℤ) {lo c : ℕ} (hlo : lo ≤ c) (h : q ^ lo ∣ X) :
    ∃ a, lo ≤ a ∧ a ≤ c ∧ ∀ i ≤ c, (q ^ i ∣ X ↔ i ≤ a) :=
  ⟨Nat.findGreatest (fun i => q ^ i ∣ X) c, Nat.le_findGreatest hlo h, Nat.findGreatest_le c,
    fun _ hi => ⟨fun hi' => Nat.le_findGreatest hi hi',
      fun hia => (pow_dvd_pow q hia).trans (Nat.findGreatest_spec (P := fun i => q ^ i ∣ X) hlo h)⟩⟩

private theorem w960389 {p k : ℕ} {A B : ℤ} (hk : 9 ≤ k) :
    w635662 p A B k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private theorem w280820 {p e : ℕ} {A B : ℤ} (he : 2 ≤ e) :
    (w996587 p e A B : ℝ) = w869347 (w160820 A B ≠ 0 ∧ w638880 p A B ∧
      w448887 p A B ∧ w670146 p A B + 2 = e) := by
  simp only [w996587, w869347, show e ≠ 0 by omega, show e ≠ 1 by omega, ite_false]
  split_ifs <;> simp

open Classical in
private theorem w990936 (P : Prop) :
    w869347 P = ((if P then 1 else 0 : ℤ) : ℝ) := by
  rw [w869347]
  split_ifs <;> simp

private theorem w589667 {p : ℕ} {A B : ℤ} {a b : ℕ}
    (hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a) (hA2 : (p : ℤ) ^ 2 ∣ A ↔ 2 ≤ a) (w427030 : (p : ℤ) ^ 3 ∣ A ↔ 3 ≤ a)
    (w848249 : (p : ℤ) ^ 4 ∣ A ↔ 4 ≤ a) (w347809 : (p : ℤ) ^ 2 ∣ B ↔ 2 ≤ b)
    (w789047 : (p : ℤ) ^ 3 ∣ B ↔ 3 ≤ b) (w503436 : (p : ℤ) ^ 4 ∣ B ↔ 4 ≤ b)
    (w349498 : (p : ℤ) ^ 5 ∣ B ↔ 5 ≤ b) (w515378 : (p : ℤ) ^ 6 ∣ B ↔ 6 ≤ b)
    (hD : ∀ m, (p : ℤ) ^ m ∣ w160820 A B ↔ w160820 A B = 0 ∨ m ≤ w907883 p A B)
    (w800715 : w160820 A B = 0 ∨ min (3 * a) (2 * b) ≤ w907883 p A B)
    (w652061 : a < 4 → 3 * a < 2 * b → w160820 A B ≠ 0 ∧ w907883 p A B ≤ 3 * a)
    (w180367 : b < 6 → 2 * b < 3 * a → w160820 A B ≠ 0 ∧ w907883 p A B ≤ 2 * b)
    (ha4 : a ≤ 4) (w535042 : b ≤ 6) {k : ℕ} (hk : 1 ≤ k) (w181692 : k ≤ 8) :
    w869347 (w160820 A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ w907883 p A B ∧ w907883 p A B + 1 = k + 2) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ w907883 p A B = k + 2))) =
      w869347 (w533418 p (k + 1) A B) - w869347 (w533418 p (k + 2) A B) +
      (if 5 ≤ k then
        w869347 (w592297 p (k - 4) A B) - w869347 (w592297 p (k - 3) A B)
      else 0) + w635662 p A B k := by
  interval_cases k <;> interval_cases a <;> interval_cases b <;>
    simp only [w635662, w533418, w592297, w983924, w990936,
      pow_one, hA1, hA2, w427030, w848249, w347809, w789047, w503436, w349498, w515378, hD, Nat.reduceLeDiff, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true, false_and,
      and_false, not_true_eq_false, not_false_eq_true, false_or, or_false, add_zero, sub_zero,
      ← Int.cast_sub, ← Int.cast_add, Int.cast_inj] <;>
    clear hA1 hA2 w427030 w848249 w347809 w789047 w503436 w349498 w515378 hD <;>
    generalize w907883 p A B = v at * <;>
    generalize w160820 A B = D at * <;>
    (try split_ifs) <;> omega

private theorem w091088 {p : ℕ} {A B : ℤ} {a b : ℕ}
    (hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a) (hA2 : (p : ℤ) ^ 2 ∣ A ↔ 2 ≤ a) (w427030 : (p : ℤ) ^ 3 ∣ A ↔ 3 ≤ a)
    (w789047 : (p : ℤ) ^ 3 ∣ B ↔ 3 ≤ b)
    (hD : ∀ m, (p : ℤ) ^ m ∣ w160820 A B ↔ w160820 A B = 0 ∨ m ≤ w907883 p A B)
    (w652061 : a < 4 → 3 * a < 2 * b → w160820 A B ≠ 0 ∧ w907883 p A B ≤ 3 * a)
    (w180367 : b < 6 → 2 * b < 3 * a → w160820 A B ≠ 0 ∧ w907883 p A B ≤ 2 * b)
    {k : ℕ} (w077346 : 9 ≤ k) :
    w869347 (w160820 A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ w907883 p A B ∧ w907883 p A B + 1 = k + 2) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ w907883 p A B = k + 2))) =
      w869347 (w533418 p (k + 1) A B) - w869347 (w533418 p (k + 2) A B) +
      (if 5 ≤ k then
        w869347 (w592297 p (k - 4) A B) - w869347 (w592297 p (k - 3) A B)
      else 0) + w635662 p A B k := by
  simp only [w960389 w077346, show 5 ≤ k by omega, ite_true, w533418,
    w592297, w990936, hA1, hA2, w427030, w789047, hD]
  simp only [add_zero, ← Int.cast_sub, ← Int.cast_add, Int.cast_inj]
  generalize w907883 p A B = v at *
  generalize w160820 A B = D at *
  split_ifs <;> omega

theorem w139376 : w687547 := by
  intro p hp w729210 A B
  have := Fact.mk hp
  obtain ⟨a, -, ha4, hA⟩ := w338302 (p : ℤ) A (lo := 0) (c := 4) (by norm_num)
    (by simp)
  obtain ⟨b, -, w535042, hB⟩ := w338302 (p : ℤ) B (lo := 0) (c := 6) (by norm_num)
    (by simp)
  have hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a := by simpa using hA 1 (by norm_num)
  have hD : ∀ m, (p : ℤ) ^ m ∣ w160820 A B ↔ w160820 A B = 0 ∨ m ≤ w907883 p A B :=
    fun m => padicValInt_dvd_iff m _
  have hD1 : (p : ℤ) ∣ w160820 A B ↔ w160820 A B = 0 ∨ 1 ≤ w907883 p A B := by
    simpa using hD 1
  have w570746 : (p : ℤ) ^ (3 * a) ∣ 4 * A ^ 3 :=
    dvd_mul_of_dvd_right (by rw [pow_mul']; exact pow_dvd_pow_of_dvd ((hA a ha4).mpr le_rfl) 3) 4
  have w744037 : (p : ℤ) ^ (2 * b) ∣ 27 * B ^ 2 :=
    dvd_mul_of_dvd_right (by rw [pow_mul']; exact pow_dvd_pow_of_dvd ((hB b w535042).mpr le_rfl) 2) 27
  have w800715 : w160820 A B = 0 ∨ min (3 * a) (2 * b) ≤ w907883 p A B :=
    (hD _).mp (dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans w570746)
      ((pow_dvd_pow _ (min_le_right _ _)).trans w744037))
  have w652061 : a < 4 → 3 * a < 2 * b → w160820 A B ≠ 0 ∧ w907883 p A B ≤ 3 * a := by
    intro ha hab
    have h := w587504 (e := 3) hp (w308805 w729210) ((hA a ha4).mpr le_rfl)
      (by rw [hA (a + 1) (by omega)]; omega)
    rw [← dvd_add_left ((pow_dvd_pow _ (by omega : 3 * a + 1 ≤ 2 * b)).trans w744037)] at h
    change ¬ _ ∣ w160820 A B at h
    rw [hD] at h
    push Not at h
    exact ⟨h.1, by omega⟩
  have w180367 : b < 6 → 2 * b < 3 * a → w160820 A B ≠ 0 ∧ w907883 p A B ≤ 2 * b := by
    intro hb hab
    have h := w587504 (e := 2) hp (w472715 hp w729210)
      ((hB b w535042).mpr le_rfl) (by rw [hB (b + 1) (by omega)]; omega)
    rw [← dvd_add_right ((pow_dvd_pow _ (by omega : 2 * b + 1 ≤ 3 * a)).trans w570746)] at h
    change ¬ _ ∣ w160820 A B at h
    rw [hD] at h
    push Not at h
    exact ⟨h.1, by omega⟩
  have w338317 : ¬ p < 5 := by omega
  have hA2 := hA 2 (by norm_num)
  have w427030 := hA 3 (by norm_num)
  have w848249 := hA 4 le_rfl
  have w347809 := hB 2 (by norm_num)
  have w789047 := hB 3 (by norm_num)
  have w503436 := hB 4 (by norm_num)
  have w349498 := hB 5 (by norm_num)
  have w515378 := hB 6 le_rfl
  have w685743 : w638880 p A B ↔
      (w160820 A B = 0 ∨ 2 ≤ w907883 p A B) ∧ (1 ≤ a → 2 ≤ b) := by
    simp only [w638880, w338317, false_or, hA1, w347809, hD]
  have w418967 : w448887 p A B ↔ ¬ (4 ≤ a ∧ 6 ≤ b) := by
    simp only [w448887, w848249, w515378]
  have w123776 : w059455 p A B =
      if w160820 A B = 0 ∨ 1 ≤ w907883 p A B then if 1 ≤ a then 2 else 1 else 0 := by
    simp only [w059455, w338317, hD1, hA1, ite_false]
  have w500537 : ∀ e, (w160820 A B ≠ 0 ∧ w638880 p A B ∧ w448887 p A B ∧
      w670146 p A B + 2 = e) ↔ w160820 A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ w907883 p A B ∧ w907883 p A B + 1 = e) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ w907883 p A B = e)) := by
    intro e
    rw [w685743, w418967, w670146, w123776]
    generalize w907883 p A B = v at *
    generalize w160820 A B = D at *
    split_ifs <;> omega
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · simp only [w990936, ← Int.cast_add, ← Int.cast_neg, Int.cast_inj]
    simp only [w996587, w638880, w533418, w983924, w338317, false_or, one_ne_zero, ite_false,
      ite_true, pow_one, hA1, w347809, hD]
    generalize w907883 p A B = v at *
    generalize w160820 A B = D at *
    split_ifs <;> omega
  · apply Int.cast_injective (α := ℝ)
    rw [w280820 le_rfl, w500537, w869347, Int.cast_zero]
    split_ifs with hc
    · revert hc w800715
      generalize w907883 p A B = v
      omega
    · rfl
  · rw [w280820 (by omega), w500537]
    rcases (show k ≤ 8 ∨ 9 ≤ k by omega) with w181692 | w077346
    · exact w589667 hA1 hA2 w427030 w848249 w347809 w789047 w503436 w349498 w515378 hD w800715 w652061 w180367
        ha4 w535042 hk w181692
    · exact w091088 hA1 hA2 w427030 w789047 hD w652061 w180367 w077346

end w387988.w007212
