module
public import P.M78297
public import P.M68396

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
open MvPolynomial
namespace w304950

theorem w555702 (A B C' D E G : ℚ) (x y : ℤ) :
    val (w098123 A B C' D E G) (x, y) =
      A * (x : ℚ) ^ 2 + B * x * y + C' * (y : ℚ) ^ 2 + D * x + E * y + G := by
  simp [val, ev, w098123]
  ring

end w304950

open w304950 in
theorem w143120 : w975579 := by
  intro w097116 w875379 w694968 f w254772 w795580
  obtain ⟨A, B, C', D, E, G, rfl⟩ := w718542 f w795580
  obtain ⟨e, he⟩ := w254772
  have hn : ∀ x y : ℕ,
      A * (x : ℚ) ^ 2 + B * x * y + C' * (y : ℚ) ^ 2 + D * x + E * y + G = (e (x, y) : ℚ) := by
    intro x y
    have := he x y
    rw [w555702] at this
    simpa using this
  have w480930 : ¬ w850933 (w098123 A B C' D E G) w483981 := by
    intro hL
    refine w097116 _ _ hL fun z hz w hw hzw => ?_
    obtain ⟨z₁, z₂⟩ := z
    obtain ⟨w₁, w₂⟩ := w
    simp only [w483981, Set.mem_ofPred_eq] at hz hw
    lift z₁ to ℕ using by exact_mod_cast hz.1
    lift z₂ to ℕ using by exact_mod_cast hz.2
    lift w₁ to ℕ using by exact_mod_cast hw.1
    lift w₂ to ℕ using by exact_mod_cast hw.2
    rw [he, he] at hzw
    have := e.injective (by exact_mod_cast hzw)
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2]
  have w037488 : ¬ v820467 (w098123 A B C' D E G) := by
    intro hT
    obtain ⟨n, hn'⟩ := w694968 _ (w875379 _ hT)
    exact hn' ⟨((e.symm n).1, (e.symm n).2), by rw [he, Prod.mk.eta, Equiv.apply_symm_apply]⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, 2 * A = a :=
    ⟨(e (2, 0) : ℤ) - 2 * e (1, 0) + e (0, 0), by
      push_cast
      rw [← hn, ← hn, ← hn]
      push_cast
      ring⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, B = b :=
    ⟨(e (1, 1) : ℤ) - e (1, 0) - e (0, 1) + e (0, 0), by
      push_cast
      rw [← hn, ← hn, ← hn, ← hn]
      push_cast
      ring⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, 2 * C' = c :=
    ⟨(e (0, 2) : ℤ) - 2 * e (0, 1) + e (0, 0), by
      push_cast
      rw [← hn, ← hn, ← hn]
      push_cast
      ring⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (max (max |2 * D| |2 * E|) |2 * G|)
  have w416683 : |2 * D| ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have w075212 : |2 * E| ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hKG : |2 * G| ≤ K := le_trans (le_max_right _ _) hK
  have w362272 := abs_le.1 w416683
  have w607504 := abs_le.1 w075212
  have w603743 := abs_le.1 hKG
  have hK0 : (0 : ℚ) ≤ K := by positivity
  have w350689 : 1 ≤ a := by
    rcases lt_trichotomy a 0 with h | h | h
    · exfalso
      have h' : (a : ℚ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
      have w573381 := hn (K + 1) 0
      have hpos : (0 : ℚ) ≤ e ((K + 1 : ℕ), 0) := by positivity
      push_cast at w573381
      have h1 : 2 * D * ((K : ℚ) + 1) ≤ K * ((K : ℚ) + 1) :=
        mul_le_mul_of_nonneg_right w362272.2 (by positivity)
      have h2 : 2 * A * ((K : ℚ) + 1) ^ 2 ≤ -1 * ((K : ℚ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by rw [ha]; exact h') (by positivity)
      nlinarith
    · exfalso
      subst h
      refine w480930 (w226039 A B C' D E G 1 0 0 1 (by norm_num) (by norm_num) le_rfl le_rfl
        (by norm_num) ?_)
      push_cast at ha
      linarith
    · omega
  have hc1 : 1 ≤ c := by
    rcases lt_trichotomy c 0 with h | h | h
    · exfalso
      have h' : (c : ℚ) ≤ -1 := by exact_mod_cast (by omega : c ≤ -1)
      have w573381 := hn 0 (K + 1)
      have hpos : (0 : ℚ) ≤ e (0, (K + 1 : ℕ)) := by positivity
      push_cast at w573381
      have h1 : 2 * E * ((K : ℚ) + 1) ≤ K * ((K : ℚ) + 1) :=
        mul_le_mul_of_nonneg_right w607504.2 (by positivity)
      have h2 : 2 * C' * ((K : ℚ) + 1) ^ 2 ≤ -1 * ((K : ℚ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by rw [hc]; exact h') (by positivity)
      nlinarith
    · exfalso
      subst h
      refine w480930 (w226039 A B C' D E G 0 1 1 0 (by norm_num) le_rfl (by norm_num)
        (by norm_num) le_rfl ?_)
      push_cast at hc
      linarith
    · omega
  have w440422 : (1 : ℚ) ≤ a := by exact_mod_cast w350689
  have w780043 : (1 : ℚ) ≤ c := by exact_mod_cast hc1
  have ha0 : (a : ℚ) ≠ 0 := by positivity
  by_cases hsq : IsSquare (b ^ 2 - a * c)
  swap
  · exfalso
    apply w037488
    have hΔ : ((b ^ 2 - a * c : ℤ) : ℚ) ≠ 0 := by
      intro h0
      exact hsq ⟨0, by exact_mod_cast (by simpa using h0 : ((b ^ 2 - a * c : ℤ) : ℚ) = 0)⟩
    right
    refine ⟨C (a : ℚ) * X 0 + C (b : ℚ) * X 1 + C D,
      X 1 - C ((a * E - b * D) / ((b ^ 2 - a * c : ℤ) : ℚ)), b ^ 2 - a * c, 1 / (2 * a),
      ((a * E - b * D) ^ 2 / ((b ^ 2 - a * c : ℤ) : ℚ) + 2 * a * G - D ^ 2) / (2 * a), hsq, ?_⟩
    refine MvPolynomial.funext fun x => ?_
    simp only [w098123, map_add, map_mul, map_pow, map_sub, eval_C, eval_X]
    push_cast at hΔ ⊢
    rw [hb, show A = a / 2 by linarith, show C' = c / 2 by linarith]
    field_simp
    ring
  obtain ⟨s, hs⟩ := hsq
  have hs' : ((|s| : ℤ) : ℚ) ^ 2 = (b : ℚ) ^ 2 - a * c := by
    have : (|s| : ℤ) ^ 2 = b ^ 2 - a * c := by rw [sq_abs, hs]; ring
    exact_mod_cast this
  rcases lt_trichotomy b 0 with w055743 | w055743 | w055743
  · exfalso
    have w718680 : |s| < -b := by nlinarith [abs_nonneg s, abs_mul_abs_self s]
    have w267618 : ((|s| : ℤ) : ℚ) < -b := by exact_mod_cast w718680
    set r : ℚ := (-b - ((|s| : ℤ) : ℚ)) / a with hr
    have w870350 : (a : ℚ) * r = -b - ((|s| : ℤ) : ℚ) := by rw [hr]; field_simp
    have hr0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by linarith)
    refine w480930 (w226039 A B C' D E G r 1 1 0 (by norm_num) hr0 (by norm_num) (by norm_num)
      le_rfl ?_)
    have hz : (a : ℚ) * (A * r ^ 2 + B * r * 1 + C' * 1 ^ 2) = 0 := by
      rw [hb, show A = a / 2 by linarith, show C' = c / 2 by linarith]
      linear_combination ((a * r + b - ((|s| : ℤ) : ℚ)) / 2) * w870350 + (1 / 2 : ℚ) * hs'
    exact (mul_eq_zero.1 hz).resolve_left ha0
  · exfalso
    subst w055743
    nlinarith [mul_self_nonneg s]
  rcases (show b = 1 ∨ 2 ≤ b by omega) with hb1 | hb2
  · subst hb1
    have hac : a * c ≤ 1 := by nlinarith [mul_self_nonneg s]
    have ha' : a = 1 := by nlinarith
    have hc' : c = 1 := by nlinarith
    subst ha' hc'
    refine ⟨2 * D, 2 * E, 2 * G, MvPolynomial.funext fun x => ?_⟩
    simp only [w098123, map_add, map_mul, map_pow, eval_C, eval_X, map_ofNat]
    push_cast at ha hb hc
    linear_combination x 0 ^ 2 * ha + 2 * x 0 * x 1 * hb + x 1 ^ 2 * hc
  · exfalso
    have hb2' : (2 : ℚ) ≤ b := by exact_mod_cast hb2
    refine w746253 (fun x y =>
      A * (x : ℚ) ^ 2 + B * x * y + C' * (y : ℚ) ^ 2 + D * x + E * y + G) e hn K fun x y => ?_
    have hx : (0 : ℚ) ≤ x := by positivity
    have hy : (0 : ℚ) ≤ y := by positivity
    nlinarith [mul_nonneg (mul_nonneg hx hx) (by linarith : (0 : ℚ) ≤ a - 1),
      mul_nonneg (mul_nonneg hx hy) (by linarith : (0 : ℚ) ≤ b - 2),
      mul_nonneg (mul_nonneg hy hy) (by linarith : (0 : ℚ) ≤ c - 1),
      mul_nonneg hx (by linarith : (0 : ℚ) ≤ 2 * D + K),
      mul_nonneg hy (by linarith : (0 : ℚ) ≤ 2 * E + K), w603743.1]

end w439130.v648205.w626428
