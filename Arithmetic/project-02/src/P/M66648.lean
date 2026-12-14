import P.M14858

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w816796 : w594151 := by
  intro hN hA hR hS hO w513829 L K _ _ _ _ X E φ e ζ d s hp hφ P k hE hP hr
  have hfin : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, hp.pos, hp.pow⟩
  have prim := hR L K φ P hfin hP
  obtain ⟨O, w802905, w538570, w179563, w413218, w225275⟩ := hO L K X E φ e ζ d s hp P hE
  have w324956 := w513829 L K X E φ e ζ d s hp P k O hP hr w225275
  have sig := hS L K X E φ e ζ d s hp P hE hP
  have hper := ((hA L K X).2.2 φ φ).2.2.2.2.2.1 hfin
  have hsq := pow_orderOf_eq_one φ
  obtain ⟨m, hm⟩ := orderOf_dvd_of_pow_eq_one hp.pow
  have hn1 : orderOf φ ≠ 1 := fun h => hφ (orderOf_eq_one_iff.1 h)
  have w143865 := hfin.orderOf_pos
  generalize orderOf φ = n at *
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hp.pos)
  rw [hr] at prim
  obtain ⟨r, hk⟩ : m ∣ k := by
    have := hp.prim.dvd_of_pow_eq_one (k * n) (by rw [pow_mul, prim.pow_eq_one])
    rw [hm, mul_comm n] at this
    exact Nat.dvd_of_mul_dvd_mul_right w143865 this
  have hr0 : 0 < r % n := Nat.pos_of_ne_zero fun h => by
    obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h
    refine prim.ne_one (by omega) ?_
    rw [hk, ← mul_assoc, mul_comm m, ← hm, pow_mul, hp.prim.pow_eq_one, one_pow]
  have hn : (0 : ℝ) < n := by exact_mod_cast w143865
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have e1 : ∑ j ∈ O, ((j * k % e : ℕ) : ℝ) / e = ((∑ j ∈ O, j * (r % n) % n : ℕ) : ℝ) / n := by
    rw [Nat.cast_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [hk, hm, mul_left_comm, mul_comm n, Nat.mul_mod_mul_left, Nat.mul_mod_mod]
    push_cast
    field_simp
  have e2 : ((r % n : ℕ) : ℝ) / n ≤ (k : ℝ) / e := by
    rw [hk, hm, Nat.cast_mul, Nat.cast_mul, mul_comm (n : ℝ), mul_div_mul_left _ _ hm'.ne']
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mod_le r n) hn.le
  have w694113 : 1 / (n : ℝ) ≤ (k : ℝ) / e := le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hr0) hn.le) e2
  rw [e1] at w324956
  have num := hN n (r % n) d (w236986 L K) s O hr0 (Nat.mod_lt _ w143865) hp.w050415 hp.deg w802905 w538570 w179563 w413218
    (sig.imp_right (.imp_left fun ⟨o, a, b, Q, _, c⟩ => ⟨o, a, b, by have := (hper Q).1; omega, by
      simpa [c] using (hper Q).2⟩))
  generalize ∑ j ∈ O, j * (r % n) % n = B at *
  rcases num with h | ⟨g1, d1, h⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have : (1 : ℝ) ≤ ((r % n : ℕ) : ℝ) / n + B / n := by
      rw [← add_div, one_le_div hn]
      exact_mod_cast h
    exact .inl (by linarith)
  · have : (1 : ℝ) ≤ 4 * (((r % n : ℕ) : ℝ) / n) + B / n := by
      rw [← mul_div_assoc, ← add_div, one_le_div hn]
      exact_mod_cast h
    exact .inr (.inl ⟨g1, d1, by linarith⟩)
  · rcases sig with h | ⟨o, -, -, Q, a, b⟩ | h
    · omega
    · exact .inr (.inr (.inl ⟨le_trans (by norm_num) w694113, Q, a, by omega⟩))
    · omega
  · rcases sig with h | ⟨o, -, -, Q, a, b⟩ | h
    · omega
    · exact .inr (.inr (.inr ⟨le_trans (by norm_num) w694113, hsq, Q, a, by omega⟩))
    · omega

end w439130.w902588.w526801
