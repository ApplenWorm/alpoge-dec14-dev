module
public import P.M41261

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v625783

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

private theorem w588174 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w) (N : ℕ)
    (t : ℕ → L) (hN : t N ≠ 0) (hsum : ∑ k ∈ range (N + 1), t k = 0) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ t a ≠ 0 ∧ t b ≠ 0 ∧ w (t a) = w (t b) := by
  obtain ⟨m, hm, hmax⟩ := (range (N + 1)).exists_max_image (fun k => w (t k)) ⟨N, by simp⟩
  have w194011 : w (t N) ≤ w (t m) := hmax N (by simp)
  have w931902 : 0 < w (t m) := lt_of_lt_of_le (w.pos hN) w194011
  have hm0 : t m ≠ 0 := fun h => by simp [h] at w931902
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key : ∃ k ∈ (range (N + 1)).erase m, w (t k) = w (t m) := by
    by_contra H
    push Not at H
    have hlt : w (∑ k ∈ (range (N + 1)).erase m, t k) < w (t m) :=
      w178938 hna _ t w931902 fun k hk => lt_of_le_of_ne (hmax k (mem_of_mem_erase hk)) (H k hk)
    have w220781 : ∑ k ∈ (range (N + 1)).erase m, t k = -t m := by
      rw [← Finset.add_sum_erase _ _ hm] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [w220781, map_neg_eq_map] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, w815056⟩ := key
  have w895601 : k ≠ m := ne_of_mem_erase hk
  have w844260 : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
  have w532320 : t k ≠ 0 := fun h => by simp [h] at w815056; linarith
  rcases lt_or_gt_of_ne w895601 with h | h
  · exact ⟨k, m, h, hmN, w532320, hm0, w815056⟩
  · exact ⟨m, k, h, w844260, hm0, w532320, w815056.symm⟩

private theorem w795461 {q : ℕ} (hq : q.Prime) (u v : ℚ) (n : ℕ) (hu : ¬ q ∣ u.den) (w573381 : ¬ q ∣ v.den)
    (hn : ¬ q ∣ n + 1) : ¬ q ∣ ((u - v) / ((n + 1 : ℕ) : ℚ)).den := by
  have hf : (u - v) / ((n + 1 : ℕ) : ℚ) = Rat.divInt (u - v).num (((u - v).den * (n + 1) : ℕ) : ℤ) := by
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

theorem w376923 : w595779 := by
  intro L _ w q N c e y hq w854262 hna hy w133564 hsum w107972
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq.pos
  obtain ⟨a, b, hab, w369194, ha0, w055743, heq⟩ :=
    w588174 hna N (fun k => c k * y ^ k) (mul_ne_zero w133564 (pow_ne_zero _ hy)) hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hca : c a ≠ 0 := left_ne_zero_of_mul ha0
  have hcb : c (a + n + 1) ≠ 0 := left_ne_zero_of_mul w055743
  obtain ⟨hda, hwa⟩ := w107972 a (by omega) hca
  obtain ⟨hdb, hwb⟩ := w107972 (a + n + 1) w369194 hcb
  have hn : ¬ q ∣ n + 1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  refine ⟨(e a - e (a + n + 1)) / ((n + 1 : ℕ) : ℚ), w795461 hq _ _ n hda hdb hn, ?_⟩
  have hwy : 0 < w y := w.pos hy
  simp only [map_mul, map_pow, hwa, hwb] at heq
  have w462571 : w y ^ (n + 1) = (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) := by
    have hya : 0 < w y ^ a := pow_pos hwy a
    have h1 : (q : ℝ) ^ (-(e a : ℝ)) = (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1) := by
      have : (q : ℝ) ^ (-(e a : ℝ)) * w y ^ a = ((q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
        rw [heq]; ring
      exact mul_right_cancel₀ hya.ne' this
    have h2 : (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) =
        (q : ℝ) ^ (-(e a : ℝ)) / (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) := by
      rw [← Real.rpow_sub hQ]; ring_nf
    rw [h2, h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hQ _).ne']
  rw [← pow_left_inj₀ hwy.le (Real.rpow_pos_of_pos hQ _).le (Nat.succ_ne_zero n), w462571,
    ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
  congr 1
  push_cast
  field_simp
  ring

end w439130.v262029.w988133.v625783
