module

public import P.M97387
public import P.M12476
public import P.M70553
public import P.M27479
public import P.M12889
public import P.M08187
public import P.M24248
public import P.M09622

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w379801
open w357961 w903466 v767560 w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w048040

variable {h : v166225 L} {c : v916385 h.toExt}

theorem w386240 (p : v921748 L) : 0 ≤ h.w866283 p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem v734543 (S : ∀ p : v921748 L, w379801 h c p) (s : Finset (v921748 L)) : 0 ≤ v384309 S s :=
  Finset.sum_nonneg fun p _ => mul_nonneg (w386240 p) (S p).w017880

theorem w431700 {p : v921748 L} (T : w379801 h c p) (y z : h.W.M.F) : T.off y - T.off z ≤ dist y z * T.len := by
  rw [T.w525156 y, T.w525156 z]
  have e := T.w665885 y.w219048 z.w219048 (w560912.w432460 (w553956.w136977 h.toExt) y)
    (w560912.w432460 (w553956.w136977 h.toExt) z)
  have d := w560912.w473092 (w553956.w136977 h.toExt) y z
  have := (abs_le.1 e).2
  nlinarith [T.w017880]

theorem w564349 {p : v921748 L} (T : w379801 h c p) (y : h.W.M.F) : T.off y ≤ w225675 y * T.len := by
  have := w431700 T y 0
  rw [T.w096414] at this
  simpa [w225675] using this

theorem w774256 (S : ∀ p : v921748 L, w379801 h c p) (s : Finset (v921748 L)) (y : h.W.M.F) :
    ∑ p ∈ s, h.w866283 p * (S p).off y ≤ w225675 y * v384309 S s := by
  rw [v384309, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have := w564349 (S p) y
  nlinarith [w386240 (h := h) p]

theorem w413826 (S : ∀ p : v921748 L, w379801 h c p) (s : Finset (v921748 L)) {y : h.W.M.F} (hy : h.w152852 y) :
    -(w225675 y * v384309 S s) ≤ w357067 S s y := by
  have h0 := w553956.w488754 h.toExt hy
  have := w774256 S s y
  rw [w357067]; linarith

theorem w390102 (S : ∀ p : v921748 L, w379801 h c p) (s : Finset (v921748 L)) (y w : h.W.M.F) :
    w357067 S s w - w357067 S s y ≤ h.v319926 w - h.v319926 y + dist y w * v384309 S s := by
  have : ∑ p ∈ s, h.w866283 p * (S p).off y - ∑ p ∈ s, h.w866283 p * (S p).off w ≤ dist y w * v384309 S s := by
    rw [← Finset.sum_sub_distrib, v384309, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have := w431700 (S p) y w
    nlinarith [w386240 (h := h) p]
  rw [w357067, w357067]; linarith

theorem w249263 (S : ∀ p : v921748 L, w379801 h c p) (s : Finset (v921748 L)) {y : h.W.M.F} (hy : y.v463997 = 0) :
    w357067 S s y ≤ h.v319926 y + w225675 (w962033 y) * v384309 S s := by
  have : -(w225675 (w962033 y) * v384309 S s) ≤ ∑ p ∈ s, h.w866283 p * (S p).off y := by
    rw [v384309, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have := (S p).w857930 y hy
    nlinarith [w386240 (h := h) p]
  rw [w357067]; linarith

end w048040

namespace w048040

variable {h : v166225 L} {c : v916385 h.toExt}

theorem w034065 (x : h.W.M.F) : 0 ≤ w225675 x := dist_nonneg

theorem iterate {w809109 : ℝ} (hB : h.w292158 w809109) (w916902 : 0 ≤ w809109) (S : ∀ p : v921748 L, w379801 h c p) (s : Finset (v921748 L))
    {w : h.W.M.F} {I : Finset v642603} {δ r Λ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (w437587 : 0 ≤ Λ)
    (hw : h.w152852 w) (hI : w964890 I w) (hM : w510657 w δ r) (k : ℕ)
    (hk : ∀ j < k, Real.log (2 * (2 ^ j * r) / δ) ≤ Λ) :
    ∃ (m : h.W.M.F) (I' : Finset v642603), h.w152852 m ∧ w964890 I' m ∧ w510657 m δ (2 ^ k * r) ∧
      w357067 S s m ≤ 2 ^ k * w357067 S s w + k * 2 ^ k * (w809109 * r * Λ) ∧
      w225675 (w962033 m) ≤ 2 ^ k * w225675 (w962033 w) ∧ w225675 m ^ 2 ≤ 2 ^ k * w225675 w ^ 2 + 4 ^ k * w225675 (w962033 w) ^ 2 := by
  induction k with
  | zero => exact ⟨w, I, hw, hI, by simpa using hM, by simp, by simp, by simp; positivity⟩
  | succ k ih =>
    obtain ⟨m, I', hm, hI', w426712, hs, hp, hn⟩ := ih fun j hj => hk j (by omega)
    have hr : 0 < r := lt_of_lt_of_le hδ hδr
    have w186242 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have w424746 : δ ≤ 2 ^ k * r := le_trans hδr (le_mul_of_one_le_left hr.le w186242)
    obtain ⟨m', I'', hm', w948653, w158095, hs', hp', hn'⟩ := w587482.v863677 hB S s hδ w424746 hm hI' w426712
    have e2 : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have w033666 : (4 : ℝ) ^ (k + 1) = 4 ^ k * 4 := pow_succ 4 k
    have w463324 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine ⟨m', I'', hm', w948653, ?_, ?_, ?_, ?_⟩
    · rw [e2]; convert w158095 using 1; ring
    · have hl := hk k (lt_add_one k)
      have h0 : 0 ≤ w809109 * (2 ^ k * r) := by positivity
      have hX : w809109 * (2 ^ k * r) * Real.log (2 * (2 ^ k * r) / δ) ≤ 2 ^ k * (w809109 * r * Λ) := by
        have := mul_le_mul_of_nonneg_left hl h0
        linarith
      have w966046 : 0 ≤ 2 ^ k * (w809109 * r * Λ) := by positivity
      rw [e2]; push_cast
      nlinarith
    · rw [e2]; nlinarith
    · have hq : w225675 (w962033 m) ^ 2 ≤ 4 ^ k * w225675 (w962033 w) ^ 2 := by
        have := pow_le_pow_left₀ (w034065 (w962033 m)) hp 2
        rw [mul_pow, w463324] at this
        exact this
      rw [e2, w033666]; nlinarith

end w048040

theorem v089797 : ∃ C : ℝ, 0 < C ∧ ∀ (h : v166225 L) (w809109 : ℝ) (m0 : ℕ), v602443 h w809109 m0 →
    ∀ (c : v916385 h.toExt) (S : ∀ p : v921748 L, w379801 h c p) (s : Finset (v921748 L)) (y : h.W.M.F) (R B : ℝ),
      h.IsRat y R B → 1 ≤ R → w225675 (w962033 y) * (1 + v384309 S s) ≤ 1 →
        -(C * w809109 * R * Real.log (2 * R * (1 + v384309 S s)) ^ 2) ≤ w357067 S s y ∧ w357067 S s y ≤ h.v319926 y + 1 := by
  obtain ⟨C, hC, hnum⟩ := w587482.w608477
  refine ⟨C, hC, ?_⟩
  intro h w809109 m0 hL c S s y R B hy hR hpr
  have w423507 : 0 ≤ v384309 S s := w048040.v734543 S s
  have w660058 := w048040.w034065 (h := h) (w962033 y)
  have w575709 : w225675 (w962033 y) * v384309 S s ≤ 1 := by nlinarith
  refine ⟨?_, by have := w048040.w249263 S s hy.mean; linarith⟩
  set Θ := v384309 S s with hΘ
  have w916902 : 100 ≤ w809109 := hL.hundred
  obtain ⟨ν, hN, hbound⟩ := hnum R Θ w809109 hR w423507 w916902
  set δ : ℝ := 1 / (1 + Θ) with w930953
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [w930953, div_le_one (by linarith)]; linarith
  have w748546 : δ * Θ ≤ 1 := by
    rw [w930953, one_div, inv_mul_le_iff₀ (by linarith)]; linarith
  have hy' : h.IsRat y R (h.v319926 y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  obtain ⟨w, hw, w777156, w291673, w721472, -⟩ := w553956.v189190 hy' hδ (show R + 2 * δ ≤ 3 * R by linarith)
  obtain ⟨I, hI⟩ := w883580.Field.v690086.w605772.w122691 h.toExt hw
  have w720895 : w510657 w δ (3 * R) := w497036.w779094 h w777156 le_rfl
  set Λ := Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) with w629838
  have w437587 : 0 ≤ Λ := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 2 ^ (ν + 1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this (by linarith))
      (by linarith)
  have w918767 : ∀ j < ν, Real.log (2 * (2 ^ j * (3 * R)) / δ) ≤ Λ := by
    intro j hj
    apply Real.log_le_log (by positivity)
    have e : 2 * (2 ^ j * (3 * R)) / δ = 2 ^ (j + 1) * (3 * R) * (1 + Θ) := by
      rw [w930953]; field_simp; ring
    rw [e]
    have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (ν + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : 0 ≤ 3 * R * (1 + Θ) := by positivity
    nlinarith
  obtain ⟨m, -, hm, -, -, hs, -, hn⟩ :=
    w048040.iterate hL.box (by linarith) S s hδ (by linarith) w437587 hw hI w720895 ν w918767
  have w749115 := w553956.w136977 h.toExt
  have w653346 : w225675 w ≤ 3 * R := w080701.w936444.w152656 w749115 (by linarith) w777156.2
  have w102895 := w048040.w034065 (h := h) w
  have w683248 : w225675 (w962033 w) ≤ w225675 (w962033 y) + 2 * δ := by
    have := w883580.Field.w126253.w756133 h.toExt w y
    linarith
  have w187776 := w048040.w034065 (h := h) (w962033 w)
  have w252032 : w225675 (w962033 w) * Θ ≤ 3 := by nlinarith
  set N : ℝ := 2 ^ ν with w902749
  have w595136 : 0 < N := by positivity
  have w033666 : (4 : ℝ) ^ ν = N ^ 2 := by rw [w902749, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [w033666] at hn
  set w114542 := Real.sqrt N with w100537
  have hsN : w114542 ^ 2 = N := Real.sq_sqrt w595136.le
  have w800707 : 0 ≤ w114542 := Real.sqrt_nonneg N
  have hY : 3 * R * (1 + Θ) ≤ w114542 := by
    have := Real.abs_le_sqrt hN
    rwa [abs_of_nonneg (by positivity)] at this
  have hnm : w225675 m ≤ w114542 * (3 * R) + N * w225675 (w962033 w) := by
    have hm0 := w048040.w034065 (h := h) m
    have hsq : w225675 m ^ 2 ≤ (w114542 * (3 * R) + N * w225675 (w962033 w)) ^ 2 := by
      have : N * w225675 w ^ 2 ≤ N * (3 * R) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ w595136.le
        exact pow_le_pow_left₀ w102895 w653346 2
      nlinarith [mul_nonneg (mul_nonneg w800707 (by linarith : (0 : ℝ) ≤ 3 * R)) (mul_nonneg w595136.le w187776)]
    exact (pow_le_pow_iff_left₀ hm0 (by positivity) two_ne_zero).1 hsq
  have w394628 : w225675 m * Θ ≤ 4 * N := by
    have h1 : w114542 * (3 * R) * Θ ≤ N := by
      have : 3 * R * Θ ≤ w114542 := by nlinarith
      calc w114542 * (3 * R) * Θ = w114542 * (3 * R * Θ) := by ring
        _ ≤ w114542 * w114542 := mul_le_mul_of_nonneg_left this w800707
        _ = N := by rw [← hsN]; ring
    have h2 : N * w225675 (w962033 w) * Θ ≤ 3 * N := by
      have := mul_le_mul_of_nonneg_left w252032 w595136.le
      linarith
    have := mul_le_mul_of_nonneg_right hnm w423507
    linarith
  have w800715 := w048040.w413826 S s hm
  have w336380 : 0 ≤ N * (w357067 S s w + 4 + ν * (w809109 * (3 * R) * Λ)) := by linarith
  have w031654 : -(4 + ν * (w809109 * (3 * R) * Λ)) ≤ w357067 S s w := by
    have := (mul_nonneg_iff_of_pos_left w595136).1 w336380
    linarith
  have hyw : w357067 S s w - w357067 S s y ≤ 2 := by
    have := w048040.w390102 S s y w
    have hd : dist y w * Θ ≤ 2 * δ * Θ := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_right w721472 w423507
    linarith
  linarith

end w920300.w379801
