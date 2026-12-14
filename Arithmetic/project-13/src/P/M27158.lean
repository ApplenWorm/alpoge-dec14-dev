import P.M34000

section

noncomputable section
namespace w439130.v274497

theorem w559890 : w317294 := by
  intro L _ w q m hq hw hwq hm
  have hint : ∀ k : ℤ, w (k : L) ≤ 1 := fun k =>
    hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
  refine le_antisymm (hw.apply_natCast_le_one (by simp) (by simp)) (le_of_not_gt fun hlt => ?_)
  have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hm).symm
  have hb := Nat.gcd_eq_gcd_ab m q
  rw [Nat.Coprime.gcd_eq_one hcop] at hb
  have h1 : (1 : L) = (m : L) * (m.gcdA q : L) + (q : L) * (m.gcdB q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hb
    push_cast at h
    exact h
  have hmax := hw ((m : L) * (m.gcdA q : L)) ((q : L) * (m.gcdB q : L))
  rw [← h1, map_one, map_mul, map_mul] at hmax
  have ha : w (m : L) * w (m.gcdA q : L) < 1 :=
    calc _ ≤ w (m : L) * 1 := mul_le_mul_of_nonneg_left (hint _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  have hb' : w (q : L) * w (m.gcdB q : L) < 1 :=
    calc _ ≤ w (q : L) * 1 := mul_le_mul_of_nonneg_left (hint _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hwq
  exact absurd hmax (not_le.mpr (max_lt ha hb'))

end w439130.v274497

end

end

section

noncomputable section
namespace w439130.v274497

open Finset

private theorem w178938 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w)
    (s : Finset ℕ) (t : ℕ → L) {M : ℝ} (hM : 0 < M) (h : ∀ k ∈ s, w (t k) < M) :
    w (∑ k ∈ s, t k) < M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hna _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem w588174 {L : Type} [Field L] {w : AbsoluteValue L ℝ}
    (hna : IsNonarchimedean w) (n : ℕ)
    (t : ℕ → L) (hn : t n ≠ 0) (hsum : ∑ k ∈ range (n + 1), t k = 0) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ∧ t a ≠ 0 ∧ t b ≠ 0 ∧ w (t a) = w (t b) := by
  obtain ⟨m, hm, hmax⟩ := (range (n + 1)).exists_max_image (fun k => w (t k)) ⟨n, by simp⟩
  have hnm : w (t n) ≤ w (t m) := hmax n (by simp)
  have w931902 : 0 < w (t m) := lt_of_lt_of_le (w.pos hn) hnm
  have hm0 : t m ≠ 0 := fun h => by simp [h] at w931902
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key : ∃ k ∈ (range (n + 1)).erase m, w (t k) = w (t m) := by
    by_contra H
    push Not at H
    have hlt : w (∑ k ∈ (range (n + 1)).erase m, t k) < w (t m) :=
      w178938 hna _ t w931902 fun k hk => lt_of_le_of_ne (hmax k (mem_of_mem_erase hk)) (H k hk)
    have w220781 : ∑ k ∈ (range (n + 1)).erase m, t k = -t m := by
      rw [← Finset.add_sum_erase _ _ hm] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [w220781, map_neg_eq_map] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, w815056⟩ := key
  have w895601 : k ≠ m := ne_of_mem_erase hk
  have w999132 : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
  have w532320 : t k ≠ 0 := fun h => by simp [h] at w815056; linarith
  rcases lt_or_gt_of_ne w895601 with h | h
  · exact ⟨k, m, h, hmn, w532320, hm0, w815056⟩
  · exact ⟨m, k, h, w999132, hm0, w532320, w815056.symm⟩

private theorem w795461 {q : ℕ} (hq : q.Prime) (u v : ℚ) (n : ℕ) (hu : ¬ q ∣ u.den)
    (w573381 : ¬ q ∣ v.den)
    (hn : ¬ q ∣ n + 1) : ¬ q ∣ ((u - v) / ((n + 1 : ℕ) : ℚ)).den := by
  have hf : (u - v) / ((n + 1 : ℕ) : ℚ) =
      Rat.divInt (u - v).num (((u - v).den * (n + 1) : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [← div_div, Rat.num_div_den]
  have h1 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ (u - v).den * (n + 1) := by
    rw [hf]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have h2 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ u.den * v.den * (n + 1) :=
    h1.trans (Nat.mul_dvd_mul_right (Rat.sub_den_dvd u v) _)
  intro hd
  rcases (Nat.Prime.dvd_mul hq).mp (hd.trans h2) with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hu h
    · exact w573381 h
  · exact hn h

theorem w759108 : w683398 := by
  intro L _ w q m N c e y hq w125084 hna hN hy w672386 hsum w107972
  have w595136 : (0 : ℝ) < N := lt_trans one_pos hN
  obtain ⟨a, b, hab, w367314, ha0, w055743, heq⟩ :=
    w588174 hna m (fun k => c k * y ^ k) (mul_ne_zero w672386 (pow_ne_zero _ hy)) hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hca : c a ≠ 0 := left_ne_zero_of_mul ha0
  have hcb : c (a + n + 1) ≠ 0 := left_ne_zero_of_mul w055743
  obtain ⟨hda, hwa⟩ := w107972 a (by omega) hca
  obtain ⟨hdb, hwb⟩ := w107972 (a + n + 1) w367314 hcb
  have hn : ¬ q ∣ n + 1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  refine ⟨(e a - e (a + n + 1)) / ((n + 1 : ℕ) : ℚ), w795461 hq _ _ n hda hdb hn, ?_⟩
  have hwy : 0 < w y := w.pos hy
  simp only [map_mul, map_pow, hwa, hwb] at heq
  have w462571 : w y ^ (n + 1) = N ^ ((e (a + n + 1) : ℝ) - e a) := by
    have hya : 0 < w y ^ a := pow_pos hwy a
    have h1 : N ^ (-(e a : ℝ)) = N ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1) := by
      have : N ^ (-(e a : ℝ)) * w y ^ a =
          (N ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
        rw [heq]; ring
      exact mul_right_cancel₀ hya.ne' this
    have h2 : N ^ ((e (a + n + 1) : ℝ) - e a) = N ^ (-(e a : ℝ)) / N ^ (-(e (a + n + 1) : ℝ)) := by
      rw [← Real.rpow_sub w595136]; ring_nf
    rw [h2, h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos w595136 _).ne']
  rw [← pow_left_inj₀ hwy.le (Real.rpow_pos_of_pos w595136 _).le (Nat.succ_ne_zero n), w462571,
    ← Real.rpow_natCast, ← Real.rpow_mul w595136.le]
  congr 1
  push_cast
  field_simp
  ring

end w439130.v274497

end

end

section

noncomputable section
namespace w439130.v274497

private lemma w573633 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    (n : ℤ) :
    w (n : L) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

private lemma w287010 {L : Type} [Field L] {w : AbsoluteValue L ℝ} {q n : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) < 1) (hn : ¬ q ∣ n) : 1 ≤ w (n : L) := by
  have hcop : Nat.Coprime n q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm
  have w358853 := Nat.gcd_eq_gcd_ab n q
  rw [hcop.gcd_eq_one] at w358853
  have hL : (1 : L) = (n : L) * (Nat.gcdA n q : L) + (q : L) * (Nat.gcdB n q : L) := by
    have h := congrArg (Int.cast : ℤ → L) w358853
    push_cast at h
    exact h
  by_contra hle
  have hlt := not_le.mp hle
  have h1 : w ((n : L) * (Nat.gcdA n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (w573633 hw _)) hlt
  have h2 : w ((q : L) * (Nat.gcdB n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (w573633 hw _)) hwq
  have := hw ((n : L) * (Nat.gcdA n q : L)) ((q : L) * (Nat.gcdB n q : L))
  rw [← hL, map_one] at this
  exact absurd (lt_of_le_of_lt this (max_lt h1 h2)) (lt_irrefl 1)

private lemma w296730 {L : Type} [Field L] [CharZero L] {w : AbsoluteValue L ℝ} {q : ℕ}
    (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) < 1) {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀]
  have hden := w287010 (L := L) hq hw hwq hr
  rw [div_le_one (by linarith)]
  exact (w573633 hw r.num).trans hden

private lemma w120649 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a + b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb

private lemma w683434 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a * b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb

private lemma w015215 {q : ℕ} (hq : q.Prime) {e f : ℚ} (k : ℕ) (he : ¬ q ∣ e.den)
    (hf : ¬ q ∣ f.den) : ¬ q ∣ (e + k * f).den := by
  refine w120649 hq he (w683434 hq ?_ hf)
  simpa using hq.one_lt.ne'

private lemma w745503 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    {s : Finset ℕ}
    (hs : s.Nonempty) (t : ℕ → L) {C : ℝ} (ht : ∀ i ∈ s, w (t i) < C) : w (∑ i ∈ s, t i) < C := by
  obtain ⟨b, hb, hle⟩ := hw.finset_image_add_of_nonempty t hs
  exact lt_of_le_of_lt hle (ht b hb)

theorem w973694 : w568621 := by
  intro L _ _ w q m N ρ j z w399938 e f hq hw hwq hN hρ hf w333658 hG w706942 w579332 heq
  set G := ∑ i ∈ Finset.range (m + 1), (i : L) * z i with w281082
  have w713276 : (Finset.range (m + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (m + 1)) (fun k => w (z k)) w713276
  have w624016 : z k₀ ≠ 0 := by
    intro h0
    apply hG
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : w (z i) ≤ 0 := by simpa [h0] using hmax i hi
    have hzi : z i = 0 := by
      by_contra hzi
      exact absurd (w.pos hzi) (not_lt.mpr hle)
    rw [hzi, mul_zero]
  have w794020 : k₀ ≤ m := Finset.mem_range_succ_iff.mp hk₀
  obtain ⟨he₀, hv₀, -⟩ := w579332 k₀ w794020 w624016
  have w914767 : 0 < w G := w.pos hG
  set μ : ℚ := e k₀ + k₀ * f with hμ
  set t : ℕ → L := fun i => z i * (w399938 i - ρ * e i) + ρ *
      (z i * (((e i + i * f : ℚ) : L) - (μ : L))) with ht
  have hsum : ∑ i ∈ Finset.range (m + 1), t i
      = ∑ i ∈ Finset.range (m + 1), z i * w399938 i + ρ * f * G - ρ * μ * ∑ i ∈ Finset.range (m + 1),
          z i := by
    rw [w281082, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ht]
    push_cast
    ring
  rw [w333658, mul_zero, sub_zero] at hsum
  have w036682 : G * (j - ρ * f) = -∑ i ∈ Finset.range (m + 1), t i := by
    rw [hsum]
    linear_combination heq
  have hlt : w (G * (j - ρ * f)) < w G := by
    rw [w036682, w.map_neg]
    refine w745503 hw ⟨0, by simp⟩ t fun i hi => ?_
    have w588651 : i ≤ m := Finset.mem_range_succ_iff.mp hi
    by_cases hzi : z i = 0
    · simpa [ht, hzi] using w914767
    obtain ⟨w429416, w731994, w345261⟩ := w579332 i w588651 hzi
    have hzpos : 0 < w (z i) := w.pos hzi
    have h1 : w (z i * (w399938 i - ρ * e i)) < w G := by
      rw [map_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hzpos w345261) (w706942 i w588651)
    have h2 : w (ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L)))) < w G := by
      by_cases w573381 : e i + i * f = μ
      · simpa [w573381] using w914767
      have w078765 : w (z i) < w (z k₀) := by
        refine lt_of_le_of_ne (hmax i hi) fun w933906 => w573381 ?_
        rw [w731994, hv₀] at w933906
        have hr := le_antisymm ((Real.rpow_le_rpow_left_iff hN).mp w933906.le)
          ((Real.rpow_le_rpow_left_iff hN).mp w933906.ge)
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
        _ ≤ w G := w706942 k₀ w794020
    exact lt_of_le_of_lt (hw _ _) (max_lt h1 h2)
  rw [map_mul] at hlt
  exact (mul_lt_iff_lt_one_right w914767).mp hlt

end w439130.v274497

end

end
