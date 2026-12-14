module

public import P.M82972
public import P.M03106

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w497097

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}
  (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321)

theorem w549738 {X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q} {w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'}
    (h : R.w903134 X w698149) (hQq : ((Q : ℝ) ^ R.r') ≤ w231743.q) :
    w225675 (R.w367924 X w698149) ^ 2 ≤ ((w231743.I : ℝ) + Fintype.card R.w558414) * Fintype.card w231743.w.D * Real.log w231743.q := by
  have := w231743.w107780
  have hQ : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.w325845.ne_zero⟩
  have hL := R.w118708 h
  rw [show R.w367924 X w698149 = w851296 w231743.w.W _ from rfl, w761826 hL]
  refine le_trans (w883580.w340130 hL) ?_
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  have w094685 : (1 : ℝ) ≤ w231743.q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have w146387 : (0 : ℝ) < (Q : ℝ) ^ R.r' := pow_pos (by exact_mod_cast R.w325845.pos) _
  have hlq : 0 ≤ Real.log w231743.q := Real.log_nonneg w094685
  have w497336 : Real.log ((Q : ℝ) ^ R.r') ≤ Real.log w231743.q := Real.log_le_log w146387 hQq
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [Real.log_pow] at w497336 ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card w231743.w.D), Nat.cast_nonneg (α := ℝ) w231743.I,
    Nat.cast_nonneg (α := ℝ) (Fintype.card R.w558414),
    mul_le_mul_of_nonneg_left w497336 (mul_nonneg (Nat.cast_nonneg (α := ℝ) w231743.I) (Nat.cast_nonneg (α := ℝ) (Fintype.card w231743.w.D)))]

theorem w550935 {k : ℝ} (hk : 0 ≤ k) (hx : 1 ≤ w231743.x) (hq : (R.q₀ : ℝ) ≤ 2 * w231743.x ^ k) :
    (R.v958648 : ℝ) ≤ 2 * k * w231743.x + 4 := by
  have hη : 0 < w231743.η := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) w231743.w835297
  have w029106 : 0 < R.w253013 := div_pos hη (by exact_mod_cast R.w309291)
  have hf1 : R.w253013 ≤ 1 / 50 := by
    have w911673 : w231743.x ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    have := R.w020665
    have : w231743.η * w231743.x ^ (-6 : ℝ) ≤ w231743.η := mul_le_of_le_one_right hη.le w911673
    show w231743.η / R.M₀ ≤ 1 / 50
    linarith [w231743.w551512]
  have hW : 1 / 2 ≤ R.w253013 * w548596 R.w253013 := by
    have h1 : Real.log 2 / R.w253013 - 1 < w548596 R.w253013 := Nat.sub_one_lt_floor _
    have h2 : R.w253013 * (Real.log 2 / R.w253013 - 1) = Real.log 2 - R.w253013 := by field_simp
    have h3 := Real.log_two_gt_d9
    nlinarith
  have w190203 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.one_lt.le
  have w800729 : 0 ≤ R.w388437 := Real.log_nonneg w190203
  have w395875 : R.w388437 ≤ 1 + k * w231743.x := by
    have hxk : 0 < w231743.x ^ k := Real.rpow_pos_of_pos (by linarith) _
    have h1 : R.w388437 ≤ Real.log (2 * w231743.x ^ k) := Real.log_le_log (by linarith) hq
    rw [Real.log_mul (by norm_num) hxk.ne', Real.log_rpow (by linarith)] at h1
    have h2 : Real.log w231743.x ≤ w231743.x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hy : R.w388437 / (R.w253013 * w548596 R.w253013) ≤ 2 * R.w388437 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hc := Nat.ceil_lt_add_one (show 0 ≤ R.w388437 / (R.w253013 * w548596 R.w253013) from div_nonneg w800729 (by linarith))
  show ((⌈R.w388437 / (R.w253013 * w548596 R.w253013)⌉₊ + 1 : ℕ) : ℝ) ≤ _
  push_cast
  linarith

theorem w327478 : (w231743.N : ℝ) ≤ w231743.I * w231743.x := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin w231743.N)))
    (t := (Finset.univ : Finset (Fin w231743.I))) (f := w231743.w683382) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  push_cast
  calc (∑ b : Fin w231743.I, ((Finset.univ.filter fun ν => w231743.w683382 ν = b).card : ℝ)) ≤ ∑ _b : Fin w231743.I, w231743.x :=
        Finset.sum_le_sum fun b _ => w231743.w335799 b
    _ = w231743.I * w231743.x := by simp

end w920300.w497097
