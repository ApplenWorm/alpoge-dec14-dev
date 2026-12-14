module

public import P.M51188
public import P.M23067
public import P.M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w767491

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w857552 {w : w883580.w178017} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : w561867 Pl w776805 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a q α)]
    (ha : e.w077896 a q) (w158765 : a ≤ 2) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (wi : ℤ) {t : ℝ≥0}
    {R' : ℕ} {y : w889322 w (Box q)} {R₁ D₁ w443317 z S S₁ w480636 : ℝ} (hr : v477383.w142918 S S₁ w480636)
    (hqa : ∀ α, Real.log (e.w342685 a q α) ≤ z) (hz : 1 ≤ z) (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hσ1 : 1 ≤ Fintype.card σ)
    (hR : R₁ + 300 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁) (hD : D₁ + 10 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9)
    (h : v542217 (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => e.v049779 (ν v) y) R₁ D₁ w443317) :
    v542217 (e.w066707 hν wi t R' ha y) (R₁ + 300 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D₁ + 10 * S₁ ^ 6 * Real.log S) (w443317 + 20 * w480636) := by
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.w890057
  have w807230 : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS₁
  have w749463 : 1 ≤ S₁ * w480636 := by
    have := hr.w458423
    rw [div_le_iff₀ w807230] at this
    linarith
  have w522544 : 0 < w480636 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have w702144 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.w414919])
  have w706862 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le w807230]
    linarith [Real.exp_one_lt_d9]
  set sg := Real.sqrt (Fintype.card σ * z) with hsg
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ1
  have w736648 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  have hsq : sg ^ 2 = (Fintype.card σ : ℝ) * z := Real.sq_sqrt (by linarith)
  have w917250 : 1 ≤ sg := Real.one_le_sqrt.mpr w736648
  have w686861 : sg ≤ S₁ := by nlinarith
  have w463900 : Real.log (sg / w480636) ≤ 2 * Real.log S₁ := by
    have h1 : sg / w480636 ≤ S₁ * S₁ := by
      rw [div_le_iff₀ w522544]
      nlinarith
    calc Real.log (sg / w480636) ≤ Real.log (S₁ * S₁) :=
          Real.log_le_log (div_pos (by linarith) w522544) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_mul w807230.ne' w807230.ne']; ring
  have hg : 20 * ((1 : ℝ≥0) : ℝ) * sg * (1 + Real.log (sg / w480636)) + 1 ≤ 60 * sg * Real.log S₁ + 1 := by
    rw [NNReal.coe_one, mul_one]
    nlinarith
  have w721173 : 1 ≤ sg * Real.log S₁ := by nlinarith
  have hcard : Real.log (Fintype.card (Box (e.w342685 a q))) ≤ sg ^ 2 := by
    rw [hsq, Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_prod fun α _ => by exact_mod_cast (NeZero.ne (e.w342685 a q α))]
    calc ∑ α, Real.log (e.w342685 a q α : ℝ) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hqa α
      _ = (Fintype.card σ : ℝ) * z := by simp [Finset.sum_const, Finset.card_univ]
  have w023342 : ∀ {Φ : Type} [Fintype Φ] (φ : Box (e.w342685 a q) → Φ) (X : w131897 → Box (e.w342685 a q)), w369767 X →
      H (fun o => φ (X o)) ≤ sg ^ 2 := fun φ X hX =>
    (w357961.w080701.w899499 hX.1 fun ω ω' h => by rw [h]).trans
      ((w883580.w340130 hX.1).trans hcard)
  have hρ : ((1 : ℝ≥0) : ℝ) ≤ S₁ := by rw [NNReal.coe_one]; linarith
  set g := 20 * ((1 : ℝ≥0) : ℝ) * sg * (1 + Real.log (sg / w480636)) + 1 with w799495
  have w847809 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h1 := w272972 (e.w142416 ha wi) h
  have h2 := w927296 hr 1 hρ (e.w898953 a wi) w917250 w686861 (w023342 _) (by linarith) (by linarith) h1
  have h3 := w927296 hr 1 hρ e.w011110 w917250 w686861 (w023342 _) (by linarith) (by linarith) h2
  have h4 := w927296 hr 1 hρ e.w130215 w917250 w686861 (w023342 _) (by linarith) (by linarith) h3
  have h5 := w499848 hr 1 hρ w917250 w686861 hcard (by linarith) (by linarith) (by linarith) h4
  refine w975957 h5 (by linarith) (by linarith) ?_
  rw [NNReal.coe_one]
  linarith

end w920300.w502244.w767491
