import P.M79335

noncomputable section
namespace w439130.v274497
open NumberField Module w439130.One w439130.w906888
open w351061 (ht w647290)

namespace w601188

theorem w985936 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (n : ℕ) : P (n : F) ≤ 1 := by
  have hna : IsNonarchimedean (fun x : F => P x) := fun x y => FinitePlace.add_le P x y
  exact IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna

theorem w284664 {F : Type} [Field F] [NumberField F] (w498694 : w215768) (P : FinitePlace F) {z : F}
    (hz : z ≠ 0) (hN : 0 < (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ)) :
    P z * Real.exp (order P z * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)) = 1 := by
  rw [(w498694 F P).1 z hz, mul_comm (order P z : ℝ), ← Real.rpow_def_of_pos hN, Real.rpow_intCast, zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ hN.ne')


theorem w030674 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (w498694 : w215768) (w586463 : w031864) (d : ℕ) (x₀ y : F) (e : FinitePlace F → ℤ) (P : FinitePlace F) (π : k)
    (hπ : algebraMap k F π ≠ 0) (he : order P (algebraMap k F π) = e P)
    (hA : P y * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)))
    (hB : ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P y * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧ (P x₀ = 1 → P y * P (algebraMap k F π) < 1)) :
    P y ≤ Real.exp (w758209 d x₀ e P) * min (P x₀) (P (1 - x₀)) := by
  obtain ⟨q, hq, w158248, -, w419551⟩ := w586463 F P
  set N : ℝ := (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) with w902749
  have hN : 0 < N := lt_of_lt_of_le (by exact_mod_cast hq.pos) w419551
  set E : ℝ := Real.exp (e P * Real.log N) with w730890
  have w639603 : P (algebraMap k F π) * E = 1 := by
    rw [w730890, ← he]; exact w284664 w498694 P hπ hN
  have hE : 0 < E := Real.exp_pos _
  have hy : P y = P y * P (algebraMap k F π) * E := by rw [mul_assoc, w639603, mul_one]
  by_cases h : P (d.factorial : F) = 1
  · have w877104 : d < q := by
      by_contra h'
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hq.pos (not_lt.1 h')
      have w728137 : P (d.factorial : F) = P q * P m := by rw [hm]; push_cast; exact map_mul P _ _
      have := mul_le_of_le_one_right (apply_nonneg P (q : F)) (w985936 P m)
      linarith
    obtain ⟨h1, h2⟩ := hB q hq w877104 w158248
    by_cases hc : P x₀ = 1 ∧ P (1 - x₀) = 1
    · have hlt := h2 hc.1
      have w424931 : P (y * algebraMap k F π) * N ≤ P 1 :=
        (w498694 F P).2 _ 1 one_ne_zero (by rw [map_mul, map_one]; exact hlt)
      rw [map_mul, map_one] at w424931
      have w351366 : Real.exp (w758209 d x₀ e P) = E * N⁻¹ := by
        simp only [w758209, h, hc, and_self, ite_true]
        rw [← w902749, w730890, ← Real.exp_log (inv_pos.2 hN), ← Real.exp_add, Real.log_inv]
        ring_nf
      rw [w351366, hc.1, hc.2, min_self, mul_one]
      calc P y = (P y * P (algebraMap k F π) * N) * (E * N⁻¹) := by
              rw [show P y * P (algebraMap k F π) * N * (E * N⁻¹) = P y * P (algebraMap k F π) * E * (N * N⁻¹)
                by ring, mul_inv_cancel₀ hN.ne', mul_one, ← hy]
        _ ≤ 1 * (E * N⁻¹) := mul_le_mul_of_nonneg_right w424931 (by positivity)
        _ = E * N⁻¹ := one_mul _
    · have w351366 : w758209 d x₀ e P = e P * Real.log N := by
        simp only [w758209, h, hc, ite_true, ite_false]; ring
      rw [w351366, ← w730890, hy, mul_comm E]
      exact mul_le_mul_of_nonneg_right h1 hE.le
  · have hpos : 0 < P (d.factorial : F) :=
      FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 d.factorial_ne_zero)
    have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (w985936 P _) h
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exact absurd (by simp [h0]) h
      · exact h0
    have hmax : max 1 (P (d.factorial : F))⁻¹ = (P (d.factorial : F))⁻¹ :=
      max_eq_right ((one_le_inv₀ hpos).2 hlt.le)
    have w921895 : (0 : ℝ) < 4 * d * 4 ^ d := by positivity
    have w351366 : Real.exp (w758209 d x₀ e P) = E * ((4 * d * 4 ^ d) * (P (d.factorial : F))⁻¹) ^ d := by
      simp only [w758209, h, ite_false]
      rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log w921895,
        Real.exp_log hpos, ← w902749, w730890]
      ring
    rw [hmax] at hA
    rw [w351366, hy, mul_comm E, mul_assoc _ E, mul_comm E, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hE.le

end w601188

open w601188 in
theorem w588719 : w601188 := by
  intro w982678 w498694 w586463 w777375 w328628 hTS w147088 k F _ _ _ _ _ d x₀ hd hx0 hx1
  choose w hw using (w982678 k F (algebraMap k F)).1
  choose π hπ using (w982678 k F (algebraMap k F)).2.2
  set e : FinitePlace F → ℤ := fun P => order P (algebraMap k F (π (w P)))
  have hU : w797040 k e := fun P => ⟨w P, π (w P), hw P, hπ (w P), rfl⟩
  have hfin := w147088 k F d x₀ e hx0 hx1 hU
  refine ⟨hfin.toFinset, w758209 d x₀ e, ?_, ?_, ?_⟩
  · intro P hP
    simpa using hP
  · have h1 := hTS k F d x₀ e hfin.toFinset hx0 hx1 hU
    have h2 := w328628 k F d x₀ e hfin.toFinset hU
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun P => P (d.factorial : F) = 1)]
    have hsplit : (finrank ℚ F : ℝ) * (w647290 x₀ + w836812 F + 10 * ((d : ℝ) + 1) ^ 3) =
        finrank ℚ F * (w647290 x₀ + w836812 F) + finrank ℚ F * (10 * ((d : ℝ) + 1) ^ 3) := by ring
    rw [hsplit]
    exact add_le_add h1 h2
  · intro P w' u c e' w820497 w691869 hc hsym
    have hw' : w' = w P := (w982678 k F (algebraMap k F)).2.1 P w' (w P) w820497 (hw P)
    subst hw'
    have w452736 : π (w P) ≠ 0 := by
      intro h0
      have := hπ (w P)
      rw [h0] at this
      simp [order] at this
    obtain ⟨hA, hB⟩ := w777375 k F d x₀ P (w P) (π (w P)) u c e' hd hx0 hx1 (hw P) (hπ (w P)) w691869 hc hsym
    exact w030674 w498694 w586463 d x₀ (v739766 x₀ u) e P (π (w P)) ((map_ne_zero _).2 w452736) rfl hA hB

end w439130.v274497
