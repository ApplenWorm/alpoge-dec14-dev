module

public import P.M68632
public import P.M52753

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300.w497097

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}
  (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321)

theorem w617048 : (1 : ℝ) ≤ R.sc'.T := by
  rw [R.w120267]
  exact one_le_pow₀ (le_trans (by norm_num) R.w472339)

theorem w276520 {m q : ℕ} [NeZero q] {a : w354910 L} (ha : w733139 w231743.w R.sc' R.w229224 R.B' m a)
    (hq : w668408 w231743.w R.sc' m q) {X : w131897 → w778835 w231743.w.D q} (hX : w369767 X) :
    w225675 (R.ℛ.w293067 a q X) ^ 2 ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log R.sc'.T + 1 := by
  have hc := R.w351637
  have h1 := w920300.v476373.w169249 R.ℛ (by omega) (by omega) ha ha hq hX
  rw [w206583] at h1
  have w860464 := (abs_le.mp h1).2
  obtain ⟨_, _, g, w080981, _, hon⟩ := ha
  have w857782 := R.w617048
  have w337249 : (0 : ℝ) < R.sc'.T := by linarith
  have w491383 : (g.K : ℝ) * g.η ≤ Real.log R.sc'.T :=
    (Real.le_log_iff_exp_le w337249).2 w080981.1.2.2.1
  have w156420 : w979548 m a a ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log R.sc'.T := by
    unfold w979548
    calc ∑ τ, w081091 m (a τ) (a τ) ≤ ∑ w354584 : L ≃ₐ[ℚ] L, (m : ℝ) * Real.log R.sc'.T := by
          refine Finset.sum_le_sum fun τ _ => ?_
          refine le_trans (w796912 (hon τ).2.1 (hon τ).2.2 (hon τ).1.1) ?_
          exact mul_le_mul_of_nonneg_left w491383 (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have w032394 : R.sc'.e * R.sc'.T ^ 2 ≤ 1 := by
    rw [R.e'_eq]
    have w216720 : R.sc'.T ^ 2 ≤ R.sc'.T ^ R.w229224 := pow_le_pow_right₀ w857782 (by omega)
    have w236722 : (0 : ℝ) < R.sc'.T ^ R.w229224 := by positivity
    rw [inv_mul_le_iff₀ w236722, mul_one]
    exact w216720
  linarith

theorem w364545 {X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q} {w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'}
    (h : R.w903134 X w698149) (hT : ∀ k, w733139 w231743.w R.sc' R.w229224 R.B' w231743.w246276 (w342988 w231743.a₀ (R.S k)))
    (hA : w668408 w231743.w R.sc' w231743.w246276 w231743.q) :
    w225675 (R.w654339 X) ^ 2 ≤
      Fintype.card R.w558414 * (Fintype.card (L ≃ₐ[ℚ] L) * w231743.w246276 * Real.log R.sc'.T + 1) := by
  have := w231743.w107780
  have h1 : w369767 (v908891 (fun o k => X k o) (fun o b => w698149 b o)) := h
  have w404303 : w369767 (fun o k => X k o) := w063112.w812984 h1
  have hs := w920300.w717963.w446847 w231743.w w404303 (fun k => R.ℛ.w293067 (w342988 w231743.a₀ (R.S k)) w231743.q (X k))
    (fun k => R.ℛ.w252960 (X k) (hT k) hA (R.w208513 h k)) (fun k => R.ℛ.fix (X k) (hT k) hA (R.w208513 h k))
  rw [show R.w654339 X = w381257 Finset.univ (fun k => R.ℛ.w293067 (w342988 w231743.a₀ (R.S k)) w231743.q (X k)) from rfl, hs]
  calc ∑ k, w225675 (R.ℛ.w293067 (w342988 w231743.a₀ (R.S k)) w231743.q (X k)) ^ 2
      ≤ ∑ _k : R.w558414, ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * w231743.w246276 * Real.log R.sc'.T + 1) :=
        Finset.sum_le_sum fun k _ => R.w276520 (hT k) hA (R.w208513 h k)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem w670481 {X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q} {w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'}
    (h : R.w903134 X w698149) :
    w225675 (R.w350316 X w698149) ^ 2 ≤ Fintype.card R.w558414 * Fintype.card w231743.w.D * Real.log w231743.q := by
  have := w231743.w107780
  have hL := R.w225230 h
  rw [show R.w350316 X w698149 = w851296 w231743.w.W _ from rfl, w761826 hL]
  refine le_trans (w883580.w340130 hL) (le_of_eq ?_)
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

end w920300.w497097
