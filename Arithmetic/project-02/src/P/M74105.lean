import P.M34108

namespace w439130.Flat.v033979

namespace w915604

private abbrev v425603 {r : ℕ} (j : Fin 3) (e' k : ℕ) (he : e' < r ^ 2) (hk : k < r ^ 3 + 1) : v943885 r :=
  Sum.inl (j, false, ⟨e', he⟩, ⟨k, hk⟩)

private lemma w006839 {r m δ y : ℕ} (j : Fin 3) (e' k : ℕ) (he : e' < r ^ 2) (hk : k < r ^ 3 + 1)
    (h1 : δ + 1 ≤ (e' + 1) * y) (h2 : y ≤ max m (δ + 1)) (h3 : k * y ≤ m)
    (h4 : r * max ((e' + 1) * y) (δ + 1 + m - k * y) ≤ r * min m 1 + (r + 2) * δ + m) :
    ∃ (f : v943885 r) (y : ℕ), f.v761929 = j ∧ w077896 f m δ y ∧ r * w630835 f m δ y ≤ r * min m 1 + (r + 2) * δ + m :=
  ⟨v425603 j e' k he hk, y, rfl, ⟨rfl, h1, h2, h3⟩, h4⟩

private lemma w902448 {r a b c : ℕ} (ha : r * a ≤ c) (hb : r * b ≤ c) : r * max a b ≤ c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

end w915604

open w915604 in
theorem w903730 : w915604 := by
  intro r m δ j hr
  have w367731 : 4 ≤ r ^ 2 := by nlinarith
  have w504127 : r ^ 2 ≤ r ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have w227885 : r ≤ r ^ 2 := by nlinarith
  by_cases hA : max (r ^ 2) (r * (δ + 1)) ≤ m
  ·
    have hm1 : r ^ 2 ≤ m := le_trans (le_max_left _ _) hA
    have w304552 : r * (δ + 1) ≤ m := le_trans (le_max_right _ _) hA
    have w967578 : 0 < r := by omega
    have hdm := Nat.div_add_mod m r
    have w245098 := Nat.mod_lt m w967578
    set q := m / r
    set s := m % r
    have hq : δ + 1 ≤ q := by
      by_contra hc; push_neg at hc
      have : r * q ≤ r * δ := Nat.mul_le_mul_left r (by omega)
      nlinarith
    have w159613 : min m 1 = 1 := by rw [min_eq_right]; nlinarith
    refine w006839 (y := q) j 0 r (by nlinarith) (by nlinarith) (by omega) ?_ ?_ ?_
    · exact le_trans (by nlinarith) (le_max_left _ _)
    · nlinarith
    · rw [w159613]
      have hsub : δ + 1 + m - r * q = δ + 1 + s := by omega
      rw [hsub]
      apply w902448
      · nlinarith
      · have : r * (δ + 1 + s) ≤ r * (δ + r) := Nat.mul_le_mul_left r (by omega)
        nlinarith
  by_cases hB : r ^ 2 ≤ δ
  ·
    push_neg at hA
    have w967578 : 0 < r := by omega
    have w590547 := Nat.div_add_mod (δ + r) r
    have w077838 := Nat.mod_lt (δ + r) w967578
    set y := (δ + r) / r
    have w932241 : r * y ≤ δ + r := by omega
    have w877708 : δ + 1 ≤ r * y := by omega
    have hypos : 0 < y := by
      rcases Nat.eq_zero_or_pos y with h | h
      · rw [h] at w877708; omega
      · exact h
    have w930122 : m < r * (δ + 1) := by
      rcases lt_max_iff.mp hA with h | h
      · nlinarith
      · exact h
    have hdm := Nat.div_add_mod m y
    have w245098 := Nat.mod_lt m hypos
    set q := m / y
    set s := m % y
    have hk : q < r ^ 3 + 1 := by
      by_contra hc; push_neg at hc
      have h1 : r ^ 3 * y ≤ q * y := Nat.mul_le_mul_right y (by omega)
      have h2 : r * (δ + 1) ≤ r * (r * y) := Nat.mul_le_mul_left r w877708
      have h3 : r * (r * y) = r ^ 2 * y := by ring
      have h4 : r ^ 2 * y ≤ r ^ 3 * y := Nat.mul_le_mul_right y w504127
      have h5 : q * y ≤ m := by nlinarith
      omega
    refine w006839 (y := y) j (r - 1) q (by omega) hk ?_ ?_ ?_ ?_
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]; exact w877708
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith
    · nlinarith
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
      have hsub : δ + 1 + m - q * y = δ + 1 + s := by
        have : q * y + s = m := by rw [mul_comm]; exact hdm
        omega
      rw [hsub]
      apply w902448
      · have h1 : r * (r * y) ≤ r * (δ + r) := Nat.mul_le_mul_left r w932241
        have h2 : r * (δ + r) = r * δ + r ^ 2 := by ring
        have h3 : (r + 2) * δ = r * δ + 2 * δ := by ring
        omega
      · have h1 : r * (δ + 1 + s) ≤ r * (δ + y) := Nat.mul_le_mul_left r (by omega)
        have h2 : r * (δ + y) = r * δ + r * y := by ring
        have h3 : (r + 2) * δ = r * δ + 2 * δ := by ring
        omega
  push_neg at hA hB
  have w462449 : m < r ^ 3 + 1 := by
    rcases lt_max_iff.mp hA with h | h
    · omega
    · have : r * (δ + 1) ≤ r * r ^ 2 := Nat.mul_le_mul_left r (by omega)
      have : r * r ^ 2 = r ^ 3 := by ring
      omega
  rcases Nat.eq_zero_or_pos m with hm | hm
  ·
    subst hm
    refine ⟨Sum.inl (j, true, ⟨δ, hB⟩, ⟨1, by omega⟩), 1, rfl, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · simp [v943885.e]
    · simp
    · simp [v943885.shift, v943885.e, v943885.k]
    · simp only [w630835, v943885.shift, Sum.elim_inl, if_true]
      have h3 : (r + 2) * δ = r * δ + 2 * δ := by ring
      omega
  ·
    have w159613 : min m 1 = 1 := by rw [min_eq_right]; omega
    refine w006839 (y := 1) j δ m hB w462449 (by omega) (by simp) (by omega) ?_
    rw [w159613]
    apply w902448
    · nlinarith
    · have : δ + 1 + m - m * 1 = δ + 1 := by omega
      rw [this]; nlinarith

end w439130.Flat.v033979
