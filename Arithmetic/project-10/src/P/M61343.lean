module
public import P.M49231

public section

namespace w387988.w007212

private lemma w122430 (m : ℕ) (φ ψ : ℤ → ℤ → ℝ) :
    w483467 m (fun A B => φ A B + ψ A B) = w483467 m φ + w483467 m ψ := by
  simp only [w483467, Finset.sum_add_distrib, add_div]

private lemma w588132 (m : ℕ) (φ ψ : ℤ → ℤ → ℝ) :
    w483467 m (fun A B => φ A B - ψ A B) = w483467 m φ - w483467 m ψ := by
  simp only [w483467, Finset.sum_sub_distrib, sub_div]

private lemma w682342 (m : ℕ) (φ : ℤ → ℤ → ℝ) :
    w483467 m (fun A B => -φ A B) = -w483467 m φ := by
  simp only [w483467, Finset.sum_neg_distrib, neg_div]

private lemma w229938 (m : ℕ) (φ : ℤ → ℤ → ℝ) (c : ℝ) :
    w483467 m (fun A B => φ A B * c) = w483467 m φ * c := by
  simp only [w483467, ← Finset.sum_mul, div_mul_eq_mul_div]

private lemma w766284 (m : ℕ) : w483467 m (fun _ _ => 0) = 0 := by
  simp [w483467]

private lemma w254450 {p : ℕ} (hp : p.Prime) (e : ℕ) (A B : ℤ) :
    w824164 (p ^ e) A B = w996587 p e A B := by
  rw [w824164, hp.factorization_pow, Finsupp.prod_single_index (by simp [w996587])]

private lemma w835511 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ)
    (A B : ℤ) : w828620 f (p ^ e) A B = w121017 f p e A B := by
  rw [w828620, hp.factorization_pow, Finsupp.prod_single_index (by simp [w121017])]

private lemma w843343 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (w729210 : 5 ≤ p) (k : ℕ) (A B : ℤ) :
    w121017 f p (k + 2) A B = (p : ℝ) ^ k := by
  simp [w121017, show ¬ p < 5 by omega]

private lemma w138121 (w046396 : w553599) (w254445 : w219400) {p : ℕ}
    (hp : p.Prime) (w729210 : 5 ≤ p) (k : ℕ) :
    w483467 (p ^ ((k + 2) * 6)) (fun A B => w635662 p A B k) =
      if k = 1 ∨ k = 2 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2)
      else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1)
      else 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases (show k ≤ 8 ∨ 9 ≤ k by omega) with hk | hk
  · interval_cases k <;>
      simp (disch := omega) [w635662, w588132, w766284,
        w046396 p hp.one_lt.le, w254445 p hp w729210]
    all_goals field_simp
    all_goals ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 9 := ⟨k - 9, by omega⟩
    split_ifs with h₁ h₂
    · omega
    · omega
    · exact w766284 _

private lemma w112111 (hsplit : w687547) (w146819 : w066107)
    (w046396 : w553599) (w254445 : w219400) {p : ℕ} (hp : p.Prime) (w729210 : 5 ≤ p) (k : ℕ) :
    w483467 (p ^ ((k + 2) * 6)) (fun A B => (w996587 p (k + 2) A B : ℝ)) =
      w178155 p k := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(hsplit p hp w729210 _ _).2.1, w483467, w178155]
  have w997474 : (fun A B => (w996587 p (k + 2) A B : ℝ)) = fun A B =>
      w869347 (w533418 p (k + 1) A B) - w869347 (w533418 p (k + 2) A B) +
      ((if 5 ≤ k then
        w869347 (w592297 p (k - 4) A B) - w869347 (w592297 p (k - 3) A B)
      else 0) + w635662 p A B k) := by
    funext A B
    rw [(hsplit p hp w729210 A B).2.2 k hk, add_assoc]
  rw [w997474, w122430, w588132, w122430,
    w138121 w046396 w254445 hp w729210,
    w146819 p hp w729210 _ _ (by omega) (by omega), w146819 p hp w729210 _ _ (by omega) (by omega)]
  rcases lt_or_ge k 5 with h5 | h5
  · simp only [not_le.mpr h5, hk.ne', ↓reduceIte, w766284, w178155]
    field_simp
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    rw [show j + 5 - 4 = j + 1 by omega, show j + 5 - 3 = j + 2 by omega]
    simp only [h5, hk.ne', ↓reduceIte, w588132, w178155,
      w254445 p hp w729210 (j + 1) ((j + 5 + 2) * 6) (by omega) (by omega),
      w254445 p hp w729210 (j + 2) ((j + 5 + 2) * 6) (by omega) (by omega)]
    field_simp
    ring

theorem w218841 : w341470 := by
  intro hsplit w146819 w046396 w254445 f p hp w729210
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨?_, fun k => ?_⟩
  · have hcoeff : w571709 f p = w571709 f (p ^ 1) := by rw [pow_one]
    have w997474 : (fun A B => (w996587 p 1 A B : ℝ)) = fun A B =>
        -(w869347 (w533418 p 2 A B) + w869347 (w983924   p 1 2 A B)) :=
      funext₂ fun A B => (hsplit p hp w729210 A B).1
    rw [hcoeff, w571709]
    simp only [w254450 hp, w835511 f hp]
    simp only [w121017, Nat.one_lt_two, ↓reduceIte, Real.one_rpow, mul_one, ← pow_mul, w997474,
      w682342, w122430, w146819 p hp w729210 2 (1 *      6) (by omega) (by omega),
      w046396 p hp.one_lt.le 1 2 (1 * 6) (by omega) (by omega)]
    field_simp
    ring
  · simp only [w571709, w254450 hp, w835511 f hp,
      w843343 f w729210, w229938, ← pow_mul,
      w112111 hsplit w146819 w046396 w254445 hp w729210]

end w387988.w007212
