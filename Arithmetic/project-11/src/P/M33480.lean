import P.M80657

section

noncomputable section
namespace w403962.w820376.v625783
open Polynomial w820376.w552837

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

theorem w632130 {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ w552837.v446644 m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [w552837.v446644, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

theorem w992315 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ w552837.v446644 n (w254519 n g)) :
    s ∈ w552837.v446644 (n + 1) g := by
  simp only [w552837.v446644, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem w682891 {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ w552837.v446644 n (w364608 n k g)) : s ∈ w552837.v446644 (n + 1) g := by
  simp only [w552837.v446644, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end Ring

variable {L : Type} [Field L]

theorem w163263 [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hd : P.natDegree = m)
    (h : ∀ s ∈ w552837.v446644 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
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
    eval_map, eval₂_at_apply]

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
  have hunit : ∀ s ∈ w552837.v446644 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 :=
      fun s hs => (hS s hs).1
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

end w403962.w820376.v625783
