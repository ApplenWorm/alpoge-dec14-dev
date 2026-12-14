import P.M80657

section

noncomputable section
namespace w403962.w820376.v625783
namespace w548288
open Polynomial w820376.w552837

variable {L : Type} [Field L] [CharZero L]

theorem w742691 {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hm : P.natDegree = m)
    (hs : ∀ s ∈ w552837.v446644 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ)
    (hk : PowerSeries.coeff 0 (P.coeff k) = 0) : P.coeff k = 0 := by
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    apply hs _ _ hk
    simp only [w552837.v446644, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, h, rfl⟩)
  · rw [← hm, hP.coeff_natDegree] at hk
    simp at hk
  · exact coeff_eq_zero_of_natDegree_lt (hm ▸ h)

theorem w777681 {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (w254519 n g).Monic ∧ (w254519 n g).natDegree = n := by
  have hle : (w254519 n g).natDegree ≤ n := by
    unfold w254519
    refine (natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans ?_)
    omega
  have hc : (w254519 n g).coeff n = 1 := by
    have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
    simp only [w254519, coeff_smul, coeff_derivative, h1, one_mul]
    rw [show ((n : PowerSeries L) + 1) =
        algebraMap ℚ (PowerSeries L) (n + 1) by simp, Algebra.smul_def,
      ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), map_one]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hc, le_antisymm hle ?_⟩
  exact le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)

theorem w991546 (n k : ℕ) (g : (PowerSeries L)[X]) :
    (w364608 n k g).Monic ∧ (w364608 n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [w364608, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem w773562 {n : ℕ} {g : (PowerSeries L)[X]} {s : PowerSeries L} :
    (s ∈ w552837.v446644 n (w254519 n g) → s ∈ w552837.v446644 (n + 1) g) ∧
    (∀ k ≤ n, s ∈ w552837.v446644 n (w364608 n k g) → s ∈ w552837.v446644 (n + 1) g) ∧
    (∀ k ≤ n, s = g.coeff k → s ∈ w552837.v446644 (n + 1) g) := by
  simp only [w552837.v446644, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun h => Or.inl (Or.inr h), fun k hk h => Or.inr ⟨k, by omega, h⟩,
    fun k hk h => Or.inl (Or.inl ⟨k, by omega, h.symm⟩)⟩

omit [CharZero L] in
theorem w150434 {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  have h0 : (hasseDeriv (n + 1) g).natDegree = 0 := by
    have := natDegree_hasseDeriv_le g (n + 1)
    omega
  have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
  rw [eq_C_of_natDegree_eq_zero h0, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one,
      one_mul, h1, C_1]

omit [CharZero L] in
theorem w750153 (k : ℕ) (g : (PowerSeries L)[X]) : (hasseDeriv k g).eval 0 =
    g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]

omit [CharZero L] in
theorem w778340 (p : (PowerSeries L)[X]) (a : PowerSeries L) :
    PowerSeries.coeff 0 (p.eval a) = (p.map PowerSeries.constantCoeff).eval
        (PowerSeries.coeff 0 a) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    eval_map, eval₂_hom]

omit [CharZero L] in
theorem w282303 {N : ℕ} {G : L[X]} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  have hlt : (derivative G).natDegree < N + 1 := by
    have := natDegree_derivative_le G
    omega
  rw [eval_eq_sum_range' hlt, Finset.sum_range_succ' (fun k => (k : L) * G.coeff k),
    Finset.sum_range_succ, coeff_derivative,
        coeff_eq_zero_of_natDegree_lt (show G.natDegree < N + 1 by omega)]
  simp only [one_pow, mul_one, zero_mul, add_zero, Nat.cast_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

omit [CharZero L] in
theorem w004189 {s : PowerSeries L} (hs : s = 0 ∨ PowerSeries.coeff 0 s ≠ 0) :
    PowerSeries.coeff 0 s * w285178 s = PowerSeries.coeff 1 s := by
  rcases hs with rfl | hs
  · simp [w285178]
  · rw [w285178]
    field_simp

theorem v159485 {n d : ℕ} {M : ℝ} (hnd : n + 1 ≤ d) (hM : 1 ≤ M) :
    2 + (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ 4 * d * 4 ^ d * M := by
  have h4 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hnd
  have w005494 : (n : ℝ) + 1 ≤ d := by exact_mod_cast hnd
  have w110546 : (1 : ℝ) ≤ d := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have w113289 : (4 : ℝ) ≤ 4 ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ d)
  have hP : (4 : ℝ) ≤ 4 ^ d * M := by nlinarith
  have h1 : (n + 2 : ℝ) * 4 ^ (n + 1) ≤ (d + 1) * 4 ^ d :=
    mul_le_mul (by linarith) h4 (by positivity) (by positivity)
  have h2 : (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ (d + 1) * (4 ^ d * M) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 w110546) (by positivity : (0 : ℝ) ≤ 4 ^ d * M)]

end w548288

open Polynomial w820376.w552837 w548288 in
theorem w668267 : w548288 := by
  intro hCB w417225 w697923 w415848 w095606 w630093 L _ _ _ w d n hnd ih g hg w795580 hsym x hx hx0
  set M := max 1 (w (d.factorial : L))⁻¹ with w357003
  set c := 4 * (d : ℝ) * 4 ^ d * M with w839225
  set B := c ^ n with w332491
  have hM : 1 ≤ M := le_max_left _ _
  have w110546 : (1 : ℝ) ≤ 4 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hc : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w110546
        (one_le_pow₀ (by norm_num))) hM
  have hB : 1 ≤ B := one_le_pow₀ hc
  have w841151 : w899317 w n (w254519 n g) := by
    intro s hs
    exact hsym s (w773562.1 hs)
  have w480182 : ∀ k ≤ n, w899317 w n (w364608 n k g) := by
    intro k hk s hs
    exact hsym s (w773562.2.1 k hk hs)
  have w354669 : ∀ k ≤ n, w (w285178 (g.coeff k)) ≤ 1 :=
      fun k hk => (hsym _ (w773562.2.2 k hk rfl)).2
  obtain ⟨w866059, w296089⟩ := w777681 hg w795580
  have hxu : PowerSeries.coeff 0 x ≠ 0 :=
    w417225 L g x hg (w742691 hg w795580 fun s hs => (hsym s hs).1) hx hx0
  obtain ⟨a, ha, hy, hyx, hyb, hc0, w144612⟩ := w095606 L w n g x hg w795580 (fun s hs => (hsym s hs).1) hx
  have w823810 : w285178 (0 : PowerSeries L) = 0 := by simp [w285178]
  have w502370 : w285178 (1 : PowerSeries L) = 0 := by simp [w285178]
  have w239411 : w (w285178 a) ≤ B := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [w823810, map_zero]
      linarith
    · exact ih _ w866059 w296089 w841151 a (ha.resolve_left ha0) ha0
  have hau : a = 0 ∨ PowerSeries.coeff 0 a ≠ 0 := by
    rcases eq_or_ne a 0 with h | ha0
    · exact Or.inl h
    · exact Or.inr (w417225 L _ a w866059 (w742691 w866059 w296089 fun s hs => (w841151 s hs).1)
        (ha.resolve_left ha0) ha0)
  have w960916 : ∀ k < n + 1 + 1, w (w285178 ((hasseDeriv k g).eval a)) ≤ B := by
    intro k hk
    by_cases hz : (hasseDeriv k g).eval a = 0
    · rw [hz, w823810, map_zero]
      linarith
    by_cases w999132 : k ≤ n
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [w750153]
        exact (w354669 k w999132).trans hB
      · obtain ⟨w906346, w742565⟩ := w991546 n k g
        exact ih _ w906346 w742565 (w480182 k w999132) _ (w144612 ha0 k w999132) hz
    · obtain rfl : k = n + 1 := by omega
      rw [w150434 hg w795580, eval_one, w502370, map_zero]
      linarith
  rcases hy with hy0 | w003997
  · obtain rfl : x = a := sub_eq_zero.1 hy0
    calc w (w285178 x) ≤ B := w239411
      _ ≤ c * B := le_mul_of_one_le_left (by linarith) hc
      _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]
  have w713276 : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 x := by
    intro h
    apply w003997
    rw [map_sub, h, sub_self]
  have hg0 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 x) = 0 := by
    rw [← w778340, hx, map_zero]
  have w752278 : ∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 x - b) := by
    intro b hb
    rw [← map_sub]
    exact hyb b hb
  obtain ⟨w417284, w779249, hgd, w568790, w654377⟩ := w415848 L w _ _ _ hg0 w713276 w752278
  have w944467 : ((g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X)).natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    have h2 := (natDegree_map_le (f := PowerSeries.constantCoeff) (p := g)).trans w795580.le
    nlinarith
  generalize (g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) = G at w417284 w779249 w568790 w654377 w944467
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 (x - a) ^ k =
      G.coeff k := by
    intro k
    rw [w654377 k, w778340, ← hasseDeriv_map, map_sub]
  obtain ⟨-, w944431⟩ := w697923 L g a (x - a) (by rw [show a + (x - a) = x by ring]; exact hx) w003997 hc0
  rw [w795580] at w944431
  simp only [hz] at w944431
  rw [← w282303 w944467] at w944431
  have w564942 : (derivative G).eval 1 ≠ 0 := by
    rw [w779249]
    exact mul_ne_zero (sub_ne_zero.2 w713276.symm) hgd
  have w075897 : ∀ k, w (G.coeff k) ≤ 4 ^ (n + 1) * M * w ((derivative G).eval 1) := by
    intro k
    refine (hCB L w G (n + 1) k w944467 w417284 w568790).1.trans ?_
    gcongr
    exact w630093 L w (n + 1) d hnd
  have w403120 : w (w285178 (x - a)) ≤ (n + 2) * 4 ^ (n + 1) * M * B := by
    have w669210 : 0 < w ((derivative G).eval 1) := w.pos w564942
    have h1 : w ((derivative G).eval 1) * w (w285178 (x - a)) ≤
        ∑ k ∈ Finset.range (n + 1 + 1), 4 ^ (n + 1) * M * w ((derivative G).eval 1) * B := by
      rw [← map_mul, eq_neg_of_add_eq_zero_left w944431, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le w _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [map_mul]
      exact mul_le_mul (w075897 k) (w960916 k (Finset.mem_range.1 hk)) (w.nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) w669210
    push_cast
    ring
  have hsum : PowerSeries.coeff 0 x * w285178 x =
      PowerSeries.coeff 0 a * w285178 a + PowerSeries.coeff 0 (x - a) * w285178 (x - a) := by
    rw [w004189 (Or.inr hxu), w004189 hau,
      w004189 (Or.inr w003997), ← map_add]
    congr 1
    ring
  have ha0 : w (PowerSeries.coeff 0 a) ≤ 2 * w (PowerSeries.coeff 0 x) := by
    have h : PowerSeries.coeff 0 a = PowerSeries.coeff 0 x + -PowerSeries.coeff 0 (x - a) := by
      rw [map_sub]
      ring
    rw [h]
    refine (w.add_le _ _).trans ?_
    rw [AbsoluteValue.map_neg]
    linarith
  have hwx : 0 < w (PowerSeries.coeff 0 x) := w.pos hxu
  have hfin : w (PowerSeries.coeff 0 x) * w (w285178 x) ≤
      w (PowerSeries.coeff 0 x) * ((2 + (n + 2) * 4 ^ (n + 1) * M) * B) := by
    rw [← map_mul, hsum]
    refine (w.add_le _ _).trans ?_
    rw [map_mul, map_mul]
    have e1 := mul_le_mul ha0 w239411 (w.nonneg _) (by positivity)
    have e2 := mul_le_mul hyx w403120 (w.nonneg _) (w.nonneg _)
    calc _ ≤ 2 * w (PowerSeries.coeff 0 x) * B +
          w (PowerSeries.coeff 0 x) * ((n + 2) * 4 ^ (n + 1) * M * B) := add_le_add e1 e2
      _ = _ := by ring
  calc w (w285178 x) ≤ (2 + (n + 2) * 4 ^ (n + 1) * M) * B := le_of_mul_le_mul_left hfin hwx
    _ ≤ c * B := mul_le_mul_of_nonneg_right (v159485 hnd hM) (by linarith)
    _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]

end w403962.w820376.v625783
