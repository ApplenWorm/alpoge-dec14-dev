module
public import P.M41261

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v625783

private lemma w573633 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) (n : ℤ) :
    w (n : L) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

private lemma w287010 {L : Type} [Field L] {w : AbsoluteValue L ℝ} {q n : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) (hn : ¬ q ∣ n) : 1 ≤ w (n : L) := by
  have hcop : Nat.Coprime n q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm
  have w358853 := Nat.gcd_eq_gcd_ab n q
  rw [hcop.gcd_eq_one] at w358853
  have hL : (1 : L) = (n : L) * (Nat.gcdA n q : L) + (q : L) * (Nat.gcdB n q : L) := by
    have h := congrArg (Int.cast : ℤ → L) w358853
    push_cast at h
    exact h
  have w781514 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  by_contra hle
  have hlt := not_le.mp hle
  have h1 : w ((n : L) * (Nat.gcdA n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (w573633 hw _)) hlt
  have h2 : w ((q : L) * (Nat.gcdB n q : L)) < 1 := by
    rw [map_mul, hwq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (w573633 hw _)) w781514
  have := hw ((n : L) * (Nat.gcdA n q : L)) ((q : L) * (Nat.gcdB n q : L))
  rw [← hL, map_one] at this
  exact absurd (lt_of_le_of_lt this (max_lt h1 h2)) (lt_irrefl 1)

private lemma w296730 {L : Type} [Field L] [CharZero L] {w : AbsoluteValue L ℝ} {q : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀]
  have hden := w287010 (L := L) hq hw hwq hr
  rw [div_le_one (by linarith)]
  exact (w573633 hw r.num).trans hden

private lemma w120649 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den) (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a + b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb

private lemma w683434 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den) (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a * b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb

private lemma w015215 {q : ℕ} (hq : q.Prime) {e f : ℚ} (k : ℕ) (he : ¬ q ∣ e.den)
    (hf : ¬ q ∣ f.den) : ¬ q ∣ (e + k * f).den := by
  refine w120649 hq he (w683434 hq ?_ hf)
  simpa using hq.one_lt.ne'

private lemma w745503 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) {s : Finset ℕ}
    (hs : s.Nonempty) (t : ℕ → L) {C : ℝ} (ht : ∀ i ∈ s, w (t i) < C) : w (∑ i ∈ s, t i) < C := by
  obtain ⟨b, hb, hle⟩ := hw.finset_image_add_of_nonempty t hs
  exact lt_of_le_of_lt hle (ht b hb)

theorem w333290 : w137372 := by
  intro L _ _ w q N ρ j z w399938 e f hq hw hwq hρ hf w333658 hG w706942 w579332 heq
  set G := ∑ i ∈ Finset.range (N + 1), (i : L) * z i with w281082
  have w713276 : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) (fun k => w (z k)) w713276
  have w624016 : z k₀ ≠ 0 := by
    intro h0
    apply hG
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : w (z i) ≤ 0 := by simpa [h0] using hmax i hi
    have hzi : z i = 0 := by
      by_contra hzi
      exact absurd (w.pos hzi) (not_lt.mpr hle)
    rw [hzi, mul_zero]
  have w120599 : k₀ ≤ N := Finset.mem_range_succ_iff.mp hk₀
  obtain ⟨he₀, hv₀, -⟩ := w579332 k₀ w120599 w624016
  have w914767 : 0 < w G := w.pos hG
  set μ : ℚ := e k₀ + k₀ * f with hμ
  set t : ℕ → L := fun i => z i * (w399938 i - ρ * e i) + ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L))) with ht
  have hsum : ∑ i ∈ Finset.range (N + 1), t i
      = ∑ i ∈ Finset.range (N + 1), z i * w399938 i + ρ * f * G - ρ * μ * ∑ i ∈ Finset.range (N + 1), z i := by
    rw [w281082, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ht]
    push_cast
    ring
  rw [w333658, mul_zero, sub_zero] at hsum
  have w036682 : G * (j - ρ * f) = -∑ i ∈ Finset.range (N + 1), t i := by
    rw [hsum]
    linear_combination heq
  have hlt : w (G * (j - ρ * f)) < w G := by
    rw [w036682, w.map_neg]
    refine w745503 hw ⟨0, by simp⟩ t fun i hi => ?_
    have w999028 : i ≤ N := Finset.mem_range_succ_iff.mp hi
    by_cases hzi : z i = 0
    · simpa [ht, hzi] using w914767
    obtain ⟨w429416, w731994, w345261⟩ := w579332 i w999028 hzi
    have hzpos : 0 < w (z i) := w.pos hzi
    have h1 : w (z i * (w399938 i - ρ * e i)) < w G := by
      rw [map_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hzpos w345261) (w706942 i w999028)
    have h2 : w (ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L)))) < w G := by
      by_cases w573381 : e i + i * f = μ
      · simpa [w573381] using w914767
      have w345852 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
      have w078765 : w (z i) < w (z k₀) := by
        refine lt_of_le_of_ne (hmax i hi) fun w933906 => w573381 ?_
        rw [w731994, hv₀] at w933906
        have hr := le_antisymm ((Real.rpow_le_rpow_left_iff w345852).mp w933906.le)
          ((Real.rpow_le_rpow_left_iff w345852).mp w933906.ge)
        exact_mod_cast neg_injective hr
      have hdiff : w (((e i + i * f : ℚ) : L) - (μ : L)) ≤ 1 := by
        rw [← Rat.cast_sub]
        refine w296730 hq hw hwq ?_
        rw [sub_eq_add_neg]
        refine w120649 hq (w015215 hq i w429416 hf) ?_
        rw [Rat.neg_den]
        exact w015215 hq k₀ he₀ hf
      rw [map_mul, map_mul]
      calc w ρ * (w (z i) * w (((e i + i * f : ℚ) : L) - (μ : L))) ≤ 1 * (w (z i) * 1) := by
            gcongr
        _ < w (z k₀) := by rw [one_mul, mul_one]; exact w078765
        _ ≤ w G := w706942 k₀ w120599
    exact lt_of_le_of_lt (hw _ _) (max_lt h1 h2)
  rw [map_mul] at hlt
  exact (mul_lt_iff_lt_one_right w914767).mp hlt

end w439130.v262029.w988133.v625783
