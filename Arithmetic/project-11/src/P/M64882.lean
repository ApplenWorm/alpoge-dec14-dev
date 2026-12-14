import P.M68960
import P.M34463
import P.M95527

section

noncomputable section

namespace w403962.w525494

open _root_.NumberField Module

variable {F : Type} [Field F] [NumberField F]

theorem w137327 (x y : 𝓞 F) : w439130.v896959.w168457 (x * y) ≤ w439130.v896959.w168457 x + w439130.v896959.w168457 y := by
  rw [w439130.v896959.w168457, w439130.v896959.w168457, w439130.v896959.w168457, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · push_cast
    exact (house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem w608365 (x y : 𝓞 F) : w439130.v896959.w168457 (x + y) ≤ max (w439130.v896959.w168457 x) (w439130.v896959.w168457 y) + 1 := by
  wlog hxy : house (x : F) ≤ house (y : F) generalizing x y
  · rw [add_comm, max_comm]
    exact this y x (not_le.1 hxy).le
  have h : max 1 (house ((x + y : 𝓞 F) : F)) ≤ 2 * max 1 (house (y : F)) := by
    have := le_max_left 1 (house (y : F))
    refine max_le (by linarith) ?_
    push_cast
    linarith [house_add_le (x : F) y, le_max_right 1 (house (y : F))]
  calc w439130.v896959.w168457 (x + y) ≤ Real.log (2 * max 1 (house (y : F))) :=
        Real.log_le_log (by positivity) h
    _ = Real.log 2 + w439130.v896959.w168457 y := Real.log_mul two_ne_zero (by positivity)
    _ ≤ max (w439130.v896959.w168457 x) (w439130.v896959.w168457 y) + 1 :=
        by linarith [le_max_right (w439130.v896959.w168457 x) (w439130.v896959.w168457 y), Real.log_two_lt_d9]

theorem w223511 (x : 𝓞 F) : w439130.v896959.w168457 (-x) = w439130.v896959.w168457 x := by
  simp [w439130.v896959.w168457, house]

theorem w196034 (x y : 𝓞 F) (hy : y ≠ 0) :
    w439130.v896959.w168457 x ≤ w439130.v896959.w168457 (x * y) + ((finrank ℚ F : ℝ) - 1) * w439130.v896959.w168457 y := by
  set M := max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1)
  have hN : 1 ≤ ‖Algebra.norm ℚ (y : F)‖ := by
    rw [← Algebra.coe_norm_int]
    simpa [Int.norm_eq_abs] using w960799.w239066 hy
  have hM : house (x : F) ≤ M := by
    refine w960799.w355204 _ (by positivity) fun σ => ?_
    calc ‖σ x‖ ≤ ‖σ x‖ * (‖σ y‖ * house (y : F) ^ (finrank ℚ F - 1)) :=
          le_mul_of_one_le_right (norm_nonneg _) (hN.trans (norm_norm_le_norm_mul_house_pow _ σ))
      _ = ‖σ ((x * y : 𝓞 F) : F)‖ * house (y : F) ^ (finrank ℚ F - 1) := by
          push_cast
          rw [map_mul, norm_mul, mul_assoc]
      _ ≤ M := mul_le_mul ((norm_embedding_le_house _ σ).trans (le_max_right _ _))
          (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _) (pow_nonneg (house_nonneg _) _)
          (by positivity)
  rw [w439130.v896959.w168457, w439130.v896959.w168457, w439130.v896959.w168457, ← Nat.cast_pred finrank_pos, ← Real.log_pow,
    ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (le_max_left _ _))) hM)

theorem w915336 : w439130.v896959.w168457 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [w439130.v896959.w168457, h]

theorem w200685 (x : 𝓞 F) (k : ℕ) : w439130.v896959.w168457 (x ^ k) ≤ k * w439130.v896959.w168457 x := by
  rw [w439130.v896959.w168457, w439130.v896959.w168457, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [house_pow]
  exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _

theorem w513518 {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    w439130.v896959.w168457 (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * w439130.v896959.w168457 (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, w915336]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [w137327 (u a ^ k a) (∏ j ∈ s, u j ^ k j), w200685 (u a) (k a)]

theorem w130867 (x : 𝓞 F) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : w439130.v896959.w168457 x ≤ s := by
  rw [w439130.v896959.w168457, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs)
    (w960799.w549901 _ _ (Real.exp_pos s).le h)

theorem w685636 (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ w439130.v896959.w168457 x :=
  Real.log_le_log (w.pos_iff.2 (by exact_mod_cast hx))
    ((w960799.w541291 w _).trans (le_max_right _ _))

theorem w742402 (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = w370835 x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [w370835, ← Rat.cast_intCast, Algebra.coe_norm_int, ← Rat.cast_abs,
    ← InfinitePlace.prod_eq_abs_norm, Real.log_prod fun w _ => pow_ne_zero _ (w.pos_iff.2 hx').ne']
  simp [Real.log_pow]

theorem w408138 (x : 𝓞 F) (hx : x ≠ 0) :
    0 ≤ w370835 x ∧ w370835 x ≤ finrank ℚ F * w439130.v896959.w168457 x := by
  refine ⟨Real.log_nonneg (w960799.w239066 hx), ?_⟩
  rw [← w742402 x hx, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (w685636 x hx w) (Nat.cast_nonneg _)

theorem w185896 (x : 𝓞 F) :
    w370835 x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  rw [w370835, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem w509958 (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w370835 (x * y) = w370835 x + w370835 y := by
  have h1 := w960799.w239066 hx
  have h2 := w960799.w239066 hy
  rw [w370835, map_mul, Int.cast_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
    w370835, w370835]

theorem w110999 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    w370835 (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * w370835 (u j) := by
  have h j := w960799.w239066 (hu j)
  simp only [w370835, map_prod, map_pow, Int.cast_prod, Int.cast_pow, Finset.abs_prod, abs_pow]
  rw [Real.log_prod fun j _ => by have := h j; positivity]
  simp [Real.log_pow]

theorem w337652 (n : ℤ) : w439130.v896959.w168457 (n : 𝓞 F) = w439130.v023688 n := by
  simp [w439130.v896959.w168457, w439130.v023688, house_intCast]

theorem w267464 (n : ℤ) : w370835 (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  rw [w370835, ← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]

theorem w269138 (n : ℤ) (hn : n ≠ 0) : w439130.v023688 n = Real.log |(n : ℝ)| := by
  rw [w439130.v023688, max_eq_right]
  exact_mod_cast Int.one_le_abs hn

theorem w900382 (n : ℤ) : Real.log |(n : ℝ)| ≤ w439130.v023688 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [w439130.v023688]
  · rw [w269138 n hn]

theorem w275051 (x : ℤ) (k : ℕ) : w439130.v023688 (x ^ k) ≤ k * w439130.v023688 x := by
  rw [w439130.v023688, w439130.v023688, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _

end w403962.w525494
