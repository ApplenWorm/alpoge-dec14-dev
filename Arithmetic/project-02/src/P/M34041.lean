import P.M35447

namespace w439130.w902588.w647378.w001147

def w891010 (a b t : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (t + 1) ×ˢ Finset.range a).filter fun q => a * q.1 + b * q.2 ≤ a * t

private theorem w298396 {a b t k : ℕ} (hab : a.Coprime b) (w532320 : 0 < k) (hka : k < a)
    (hbt : b ≤ t) : (a * t - b * k) / a + (a * t - b * (a - k)) / a + 1 = 2 * t - b := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h
      rw [Nat.coprime_zero_right] at hab
      omega
    · exact h
  have w051119 : a * (b * k / a) + b * k % a = b * k := Nat.div_add_mod (b * k) a
  have hr0 : 0 < b * k % a := by
    rcases Nat.eq_zero_or_pos (b * k % a) with h | h
    · exfalso
      have hd : a ∣ b * k := Nat.dvd_of_mod_eq_zero h
      have := Nat.le_of_dvd w532320 (hab.dvd_of_dvd_mul_left hd)
      omega
    · exact h
  have hra : b * k % a < a := Nat.mod_lt _ ha
  have hqb : b * k / a < b := by
    have h1 : a * (b * k / a) < a * b := by
      have h2 : b * k < b * a := Nat.mul_lt_mul_of_pos_left hka hb
      have h3 : a * (b * k / a) ≤ b * k := Nat.mul_div_le (b * k) a
      rw [mul_comm a b]
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  generalize b * k / a = q at w051119 hqb
  generalize b * k % a = r at w051119 hr0 hra
  obtain ⟨B, rfl⟩ : ∃ B, b = q + 1 + B := ⟨b - (q + 1), by omega⟩
  obtain ⟨U, rfl⟩ : ∃ U, t = q + 1 + B + U := ⟨t - (q + 1 + B), by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', a = r + r' := ⟨a - r, by omega⟩
  obtain ⟨k', hk'⟩ : ∃ k', r + r' = k + k' := ⟨r + r' - k, by omega⟩
  have hsub : r + r' - k = k' := by omega
  rw [hsub]
  have e1 : (r + r') * (q + 1 + B + U) - (q + 1 + B) * k = (r + r') * (B + U) + r' := by
    apply Nat.sub_eq_of_eq_add
    linarith [w051119]
  have w058584 : (q + 1 + B) * (r + r') = (q + 1 + B) * (k + k') := by rw [hk']
  have e2 : (r + r') * (q + 1 + B + U) - (q + 1 + B) * k' = (r + r') * (q + U) + r := by
    apply Nat.sub_eq_of_eq_add
    linarith [w051119, w058584]
  have ha' : 0 < r + r' := by omega
  rw [e1, e2, add_comm _ r', Nat.add_mul_div_left _ _ ha', Nat.div_eq_of_lt (by omega : r' < r + r'),
    add_comm _ r, Nat.add_mul_div_left _ _ ha', Nat.div_eq_of_lt (by omega : r < r + r')]
  omega

theorem w432622 {a b t : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a.Coprime b) (ht : b ≤ t) :
    2 * (w891010 a b t).card + (a - 1) * (b - 1) = 2 * (a * t + 1) := by
  have ha0 : 0 < a := ha
  have hcol : ∀ j ∈ Finset.range a,
      ((Finset.range (t + 1)).filter fun i => a * i + b * j ≤ a * t).card
        = (a * t - b * j) / a + 1 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hbj : b * j ≤ a * t := by nlinarith
    have w181343 : ((Finset.range (t + 1)).filter fun i => a * i + b * j ≤ a * t)
        = Finset.range ((a * t - b * j) / a + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
      rw [Nat.le_div_iff_mul_le ha0, mul_comm i a]
      constructor
      · rintro ⟨-, h⟩
        omega
      · intro h
        refine ⟨?_, by omega⟩
        have : a * i ≤ a * t := by omega
        exact Nat.le_of_mul_le_mul_left this ha0
    rw [w181343, Finset.card_range]
  have hcard : (w891010 a b t).card = ∑ j ∈ Finset.range a, ((a * t - b * j) / a + 1) := by
    unfold w891010
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← hcol j hj, Finset.card_filter]
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  rw [hcard, Finset.sum_range_succ']
  have h0 : ((n + 1) * t - b * 0) / (n + 1) + 1 = t + 1 := by
    rw [mul_zero, Nat.sub_zero, Nat.mul_div_cancel_left _ (by omega)]
  rw [h0]
  have w286148 : 2 * ∑ j ∈ Finset.range n, (((n + 1) * t - b * (j + 1)) / (n + 1) + 1)
      = n * (2 * t - b + 1) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [← Finset.sum_range_reflect]
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (g := fun _ => 2 * t - b + 1), Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    intro j hj
    rw [Finset.mem_range] at hj
    have hk : n - 1 - j + 1 = n + 1 - (j + 1) := by omega
    rw [hk]
    have := w298396 (a := n + 1) (t := t) (k := j + 1) hab (by omega) (by omega) ht
    omega
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = c + 1 + s := ⟨t - (c + 1), by omega⟩
  have hc : 2 * (c + 1 + s) - (c + 1) + 1 = c + 2 + 2 * s := by omega
  rw [hc] at w286148
  simp only [Nat.add_sub_cancel]
  nlinarith [w286148]

theorem w689208 {a b : ℕ} (hab : a.Coprime b) {i j i' j' : ℕ} (hj : j < a) (hj' : j' < a)
    (h : a * i + b * j = a * i' + b * j') : i = i' ∧ j = j' := by
  have ha : 0 < a := by omega
  have key : ∀ {i j i' j' : ℕ}, j < a → j' < a → j ≤ j' → a * i + b * j = a * i' + b * j' →
      i = i' ∧ j = j' := by
    intro i j i' j' hj hj' w610183 h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le w610183
    have h1 : a * i = a * i' + b * d := by rw [mul_add] at h; omega
    have h2 : a ∣ b * d := (Nat.dvd_add_right (dvd_mul_right a i')).mp (h1 ▸ dvd_mul_right a i)
    have h3 : a ∣ d := hab.dvd_of_dvd_mul_left h2
    have hd : d = 0 := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
    subst hd
    simp only [mul_zero, add_zero] at h1
    exact ⟨Nat.eq_of_mul_eq_mul_left ha h1, rfl⟩
  rcases le_total j j' with w610183 | w610183
  · exact key hj hj' w610183 h
  · obtain ⟨h1, h2⟩ := key hj' hj w610183 h.symm
    exact ⟨h1.symm, h2.symm⟩

end w439130.w902588.w647378.w001147
