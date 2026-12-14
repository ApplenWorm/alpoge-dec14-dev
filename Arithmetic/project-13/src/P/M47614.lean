import P.M31033

section

noncomputable section
namespace w439130.v262029.w988133.v625783
open Polynomial w439130.One

namespace w252836

section Ring
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem w777681 [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (w254519 n g).Monic ∧ (w254519 n g).natDegree = n := by
  have hc : ∀ m, (w254519 n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * ((m : R) + 1)) := by
    intro m
    rw [w254519, coeff_smul, coeff_derivative]
  have hlead : g.coeff (n + 1) = 1 := hd ▸ hg.coeff_natDegree
  have hn : (w254519 n g).coeff n = 1 := by
    rw [hc, hlead, one_mul, Algebra.smul_def]
    have h : ((n : R) + 1) = algebraMap ℚ R (n + 1) := by simp
    rw [h, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (w254519 n g).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hc, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, smul_zero]
  have w795580 : (w254519 n g).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hn]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, w795580, hn], w795580⟩

theorem w991546 [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (w364608 n k g).Monic ∧ (w364608 n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [w364608, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem w632130 {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ v446644 m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [v446644, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

theorem w992315 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ v446644 n (w254519 n g)) :
    s ∈ v446644 (n + 1) g := by
  simp only [v446644, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem w682891 {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ v446644 n (w364608 n k g)) : s ∈ v446644 (n + 1) g := by
  simp only [v446644, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end Ring

variable {L : Type} [Field L]

theorem w163263 [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hd : P.natDegree = m)
    (h : ∀ s ∈ v446644 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  intro h0
  rcases lt_trichotomy k m with hk | rfl | hk
  · exact h _ (w632130 P hk) h0
  · rw [← hd, hP.coeff_natDegree] at h0
    simp at h0
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem w698249 {s : PowerSeries L} (h : PowerSeries.coeff 0 s = 0 → s = 0) :
    PowerSeries.coeff 1 s = PowerSeries.coeff 0 s * w285178 s := by
  by_cases h0 : PowerSeries.coeff 0 s = 0
  · simp [h h0]
  · rw [w285178]
    field_simp

theorem w683544 (p : (PowerSeries L)[X]) (s : PowerSeries L) :
    (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 s) =
        PowerSeries.coeff 0 (p.eval s) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      eval_map,
    eval₂_at_apply]

theorem w282303 (G : L[X]) (N : ℕ) (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  rw [derivative_eval, sum_over_range' G (fun m => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem w825274 (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) (s : Finset ℕ)
    (f : ℕ → L) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hna _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem w935659 (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) {m d : ℕ}
    (w424745 : m ≤ d)
    (hd : w (d.factorial : L) = 1) : w (m.factorial : L) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial w424745
  have h1 : ∀ k : ℕ, w (k : L) ≤ 1 := fun k =>
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (d.factorial : L) = w (m.factorial : L) * w (c : L) := by
    rw [hc, Nat.cast_mul, map_mul]
  refine le_antisymm (h1 _) ?_
  nlinarith [h1 c, w.nonneg (m.factorial : L), w.nonneg (c : L)]

end w252836

theorem w925022 : w252836 := by
  intro hCB w417225 w697923 w415848 w095606 L _ _ _ w d n hnd hna w641150 hB g hg w795580 hS x hx hx0
  have w424745 := w252836.w777681 hg w795580
  have w664272 : w899317 w n (w254519 n g) :=
    fun s hs => hS s (w252836.w992315 hs)
  have hunit : ∀ s ∈ v446644 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hS s hs).1
  have hlead : g.coeff (n + 1) = 1 := w795580 ▸ hg.coeff_natDegree
  have w059461 : PowerSeries.coeff 0 x ≠ 0 :=
    w417225 L g x hg (w252836.w163263 hg w795580 hunit) hx hx0
  obtain ⟨a, ha, hy, hwy, w752278, hc, w144612⟩ := w095606 L w n g x hg w795580 hunit hx
  have w110581 : w (w285178 a) ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0, w285178]
    · exact hB _ w424745.1 w424745.2 w664272 a (ha.resolve_left ha0) ha0
  have w350689 : PowerSeries.coeff 1 a = PowerSeries.coeff 0 a * w285178 a := by
    refine w252836.w698249 fun h0 => ?_
    by_contra ha0
    exact w417225 L _ a w424745.1 (w252836.w163263 w424745.1 w424745.2 fun s hs => (w664272 s hs).1)
      (ha.resolve_left ha0) ha0 h0
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by ring⟩
  simp only [add_sub_cancel_left] at hy hwy w752278
  rcases hy with hy0 | hy0
  · rw [hy0, add_zero]
    exact w110581
  have hjc : ∀ k ∈ Finset.range (n + 1 + 1), w (w285178 ((hasseDeriv k g).eval a)) ≤ 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases w999132 : k = n + 1
    · subst w999132
      have h1 : hasseDeriv (n + 1) g = 1 := by
        ext m
        rw [hasseDeriv_coeff, coeff_one]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hlead]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [hm.ne']
      rw [h1, eval_one]
      simp [w285178]
    have hk' : k ≤ n := by omega
    by_cases w960916 : (hasseDeriv k g).eval a = 0
    · rw [w960916]
      simp [w285178]
    by_cases ha0 : a = 0
    · have h0 : (hasseDeriv k g).eval a = g.coeff k := by
        rw [ha0, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
        simp
      rw [h0]
      exact (hS _ (w252836.w632130 g (by omega))).2
    · have w672386 := w252836.w991546 n k g
      exact hB _ w672386.1 w672386.2 (fun s hs => hS s (w252836.w682891 hk' hs)) _
        (w144612 ha0 k hk') w960916
  have hsub : PowerSeries.coeff 0 (a + y) - PowerSeries.coeff 0 a = PowerSeries.coeff 0 y := by
    rw [map_add]
    ring
  have w000881 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 (a + y)) = 0 := by
    rw [w252836.w683544, hx, map_zero]
  have w713276 : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 (a + y) := by
    intro h
    apply hy0
    rw [map_add] at h
    linear_combination -h
  obtain ⟨w417284, w779249, w306151, w965006, w568790⟩ := w415848 L w (g.map PowerSeries.constantCoeff) _ _ w000881 w713276
    fun b hb => by rw [hsub]; exact w752278 b hb
  rw [hsub] at w417284 w779249 w965006 w568790
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 y) * X)
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k =
      G.coeff k := by
    intro k
    rw [w568790, hasseDeriv_map, w252836.w683544]
  have w944467 : G.natDegree ≤ n + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [← hz, hasseDeriv_eq_zero_of_lt_natDegree g m (by omega), eval_zero, map_zero, zero_mul]
  have hD0 : (derivative G).eval 1 ≠ 0 := by
    rw [w779249]
    exact mul_ne_zero hy0 w306151
  have hfac : w ((n + 1).factorial : L) = 1 := w252836.w935659 w hna hnd w641150
  have w201816 : ∀ k, w (G.coeff k) ≤ w ((derivative G).eval 1) := by
    intro k
    have := (hCB L w G (n + 1) k w944467 w417284 w965006).2 hna
    rwa [hfac, inv_one, one_mul] at this
  obtain ⟨-, hT⟩ := w697923 L g a y hx hy0 hc
  rw [w795580] at hT
  simp only [hz] at hT
  rw [← w252836.w282303 G (n + 1) w944467] at hT
  have w403120 : w (w285178 y) ≤ 1 := by
    have hpos : 0 < w ((derivative G).eval 1) := w.pos hD0
    have hsum : w ((derivative G).eval 1 * w285178 y) ≤ w ((derivative G).eval 1) * 1 := by
      rw [eq_neg_of_add_eq_zero_left hT, w.map_neg, mul_one]
      refine w252836.w825274 w hna _ _ hpos.le fun k hk => ?_
      rw [map_mul]
      calc w (G.coeff k) * w (w285178 ((hasseDeriv k g).eval a))
          ≤ w ((derivative G).eval 1) * 1 := mul_le_mul (w201816 k) (hjc k hk) (w.nonneg _) hpos.le
        _ = w ((derivative G).eval 1) := mul_one _
    rw [map_mul] at hsum
    exact le_of_mul_le_mul_left hsum hpos
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 y * w285178 y :=
      w252836.w698249 fun h => absurd h hy0
  have w246520 : w285178 (a + y) =
      (PowerSeries.coeff 0 a * w285178 a + PowerSeries.coeff 0 y * w285178 y) / PowerSeries.coeff 0
          (a + y) := by
    rw [w285178, map_add, w350689, hy1]
  have hxpos : 0 < w (PowerSeries.coeff 0 (a + y)) := w.pos w059461
  have hwa : w (PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 (a + y)) := by
    have h := hna (PowerSeries.coeff 0 (a + y)) (-PowerSeries.coeff 0 y)
    have e : PowerSeries.coeff 0 (a + y) + -PowerSeries.coeff 0 y = PowerSeries.coeff 0 a := by
      rw [map_add]
      ring
    rw [e, w.map_neg] at h
    exact h.trans (max_le le_rfl hwy)
  rw [w246520, map_div₀, div_le_one hxpos]
  refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul hwa w110581 (w.nonneg _) hxpos.le).trans (mul_one _).le
  · exact (mul_le_mul hwy w403120 (w.nonneg _) hxpos.le).trans (mul_one _).le

end w439130.v262029.w988133.v625783

end

end

section

noncomputable section
namespace w439130.v262029.w988133.v625783
open Polynomial w439130.One

private lemma w969352 {R : Type} [CommRing R] (g : R[X]) (a y : R) :
    g.eval (a + y) = ∑ k ∈ Finset.range (g.natDegree + 1), (hasseDeriv k g).eval a * y ^ k := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
  simp only [taylor_coeff]

private lemma w326639 {L : Type} [Field L] (c y : PowerSeries L) (k : ℕ)
    (hy : PowerSeries.coeff 0 y ≠ 0) (hc : PowerSeries.coeff 0 c = 0 → c = 0) :
    PowerSeries.coeff 1 (c * y ^ k) =
      (k : L) * (PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k) * w285178 y +
        PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k * w285178 c := by
  by_cases h0 : PowerSeries.coeff 0 c = 0
  · simp [hc h0]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hy h0
    simp only [w285178, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow, map_pow,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rcases k with _ | k
    · field_simp
      simp
    · field_simp
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem w211738 : w477578 := by
  intro L _ g a y hg hy hc
  have hsum := w969352 g a y
  rw [hg] at hsum
  constructor
  · have h := congrArg (PowerSeries.coeff 0) hsum
    simpa [map_sum, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h.symm
  · have h := congrArg (PowerSeries.coeff 1) hsum
    rw [map_zero, map_sum] at h
    simp_rw [w326639 _ _ _ hy (hc _)] at h
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact h.symm

end w439130.v262029.w988133.v625783

end

end

section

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

private theorem w588174 {L : Type} [Field L] {w : AbsoluteValue L ℝ}
    (hna : IsNonarchimedean w) (N : ℕ)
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
      have : (q : ℝ) ^ (-(e a : ℝ)) * w y ^ a =
          ((q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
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

end

end

section

noncomputable section
namespace w439130.v262029.w988133.v625783
open Polynomial

namespace w086557

variable {L : Type} [Field L]

theorem w300202 {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0)
    (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2
        ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl

end w086557

open w086557 in
theorem w602157 : w086557 := by
  intro L _ P y hP hunit w432456 hy
  by_contra h0
  set m := y.order.toNat
  have w895458 : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [w895458, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have w454381 : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := w300202 (w454381 k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) w895458 k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk w713276
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm w713276)
      apply PowerSeries.coeff_of_lt_order
      rw [w300202 (w454381 k hk) w895458 k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [w432456, map_zero] at key
  exact key rfl

end w439130.v262029.w988133.v625783

end

end
