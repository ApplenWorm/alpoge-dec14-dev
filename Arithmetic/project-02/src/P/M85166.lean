import P.M10354

namespace w439130.w285463.w733139

private lemma w654361 {a b T : ℝ} {m n t u : ℕ} (hT : 1 < T) (ha : 0 < a) (hb : 0 < b) (hmn : m ≠ n)
    (h₁ : b * T ^ (t * n) ≤ a * T ^ (t * m)) (h₂ : a * T ^ (t * m) < T * (b * T ^ (t * n)))
    (h₃ : b * T ^ (u * n) ≤ a * T ^ (u * m)) (h₄ : a * T ^ (u * m) < T * (b * T ^ (u * n))) : t = u := by
  have w744651 : 0 < T := by linarith
  have key : ∀ t u : ℕ, a * T ^ (t * m) < T * (b * T ^ (t * n)) → b * T ^ (u * n) ≤ a * T ^ (u * m) →
      t * m + u * n < t * n + u * m + 1 := by
    intro t u h h'
    have h'' := mul_lt_mul h h' (by positivity) (by positivity)
    rw [← pow_lt_pow_iff_right₀ hT]
    refine lt_of_mul_lt_mul_left (a := a * b) ?_ (by positivity)
    convert h'' using 1 <;> ring
  have e₁ := key t u h₂ h₃
  have e₂ := key u t h₄ h₁
  have e : t * m + u * n = t * n + u * m := by omega
  have e' : ((t : ℤ) - u) * ((m : ℤ) - n) = 0 := by
    have : (t : ℤ) * m + u * n = t * n + u * m := by exact_mod_cast e
    linarith
  rcases mul_eq_zero.mp e' with h | h <;> omega

theorem w459908 : v899157 := by
  classical
  intro ι _ w M Λ ρ hw hρ
  obtain ⟨T, hΛ, hT⟩ : ∃ T : ℝ, Λ ≤ T ∧ 1 < T := ⟨max Λ 2, le_max_left _ _, lt_max_of_lt_right one_lt_two⟩
  have w744651 : 0 < T := by linarith
  set N := M * Fintype.card (ι × ι) with hN
  refine ⟨ρ / T ^ N, by positivity, fun Q hQ => ?_⟩
  by_contra H
  push Not at H
  have key : ∀ t : Fin (N + 1), ∃ x : (ι → ℂ) × ι × ι, x ∈ Q ×ˢ (Finset.univ : Finset (ι × ι)) ∧ x.2.2 ≠ x.2.1 ∧
      0 < ‖x.1 x.2.1‖ / ρ ^ w x.2.1 ∧ 0 < ‖x.1 x.2.2‖ / ρ ^ w x.2.2 ∧
      ‖x.1 x.2.2‖ / ρ ^ w x.2.2 * T ^ (t * w x.2.2) ≤ ‖x.1 x.2.1‖ / ρ ^ w x.2.1 * T ^ (t * w x.2.1) ∧
      ‖x.1 x.2.1‖ / ρ ^ w x.2.1 * T ^ (t * w x.2.1) < T * (‖x.1 x.2.2‖ / ρ ^ w x.2.2 * T ^ (t * w x.2.2)) := by
    intro t
    obtain ⟨q, hq, w190203, h⟩ := H (ρ / T ^ (t : ℕ))
      ⟨div_le_div_of_nonneg_left hρ.le (by positivity) (pow_le_pow_right₀ hT.le (by omega)),
        div_le_self hρ.le (one_le_pow₀ hT.le)⟩
    have e : ∀ i, ‖q i‖ / (ρ / T ^ (t : ℕ)) ^ w i = ‖q i‖ / ρ ^ w i * T ^ (t * w i) := fun i => by
      rw [div_pow, pow_mul]
      field_simp
    simp only [e] at h
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp w190203
    have : Nonempty ι := ⟨i₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖q i‖ / ρ ^ w i * T ^ (t * w i)
    have p₀ : 0 < ‖q i₀‖ := norm_pos_iff.mpr hi₀
    have p : 0 < ‖q i‖ / ρ ^ w i * T ^ (t * w i) := lt_of_lt_of_le (by positivity) (hi i₀)
    obtain ⟨j, hj, hlt⟩ := h i fun h0 => by simp [h0] at p
    have hlt' := hlt.trans_le (mul_le_mul_of_nonneg_right hΛ (by positivity))
    exact ⟨(q, i, j), by simpa using hq, hj, pos_of_mul_pos_left p (by positivity),
      pos_of_mul_pos_left (pos_of_mul_pos_right (p.trans hlt') w744651.le) (by positivity), hi j, hlt'⟩
  choose f hf using key
  obtain ⟨t, -, u, -, w713276, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ)
    (t := Q ×ˢ (Finset.univ : Finset (ι × ι))) (f := f) (by
      rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hQ)) fun t _ => (hf t).1
  obtain ⟨-, h₀, ha, hb, h₁, h₂⟩ := hf t
  obtain ⟨-, -, -, -, h₃, h₄⟩ := hf u
  rw [← he] at h₃ h₄
  exact w713276 (Fin.ext (w654361 hT ha hb (fun h => h₀ (hw h).symm) h₁ h₂ h₃ h₄))

end w439130.w285463.w733139
