module
public import P.M77087

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
namespace v887503
open w357961 w357961.w080701 w903466

def w659810 (l : ℝ) (e : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => l.toNNReal * e (μ / l)

theorem w350335 {l : ℝ} (hl : 0 < l) (k : ℕ) (e : ℝ → ℝ≥0) :
    w734125 k (w659810 l e) = w659810 l (w734125 k e) := by
  funext μ
  simp only [w734125, w659810]
  have h1 : Real.toNNReal μ = l.toNNReal * Real.toNNReal (μ / l) := by
    rw [← Real.toNNReal_mul hl.le, mul_div_cancel₀ μ hl.ne']
  rw [h1, mul_div_assoc, ← mul_tsub, mul_div_assoc (l.toNNReal) (e (μ / l)) 2,
    ← mul_max_of_nonneg _ _ (by positivity)]

theorem w534169 {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) (μ : ℝ) : w659810 l e μ / l.toNNReal = e (μ / l) := by
  unfold w659810
  exact mul_div_cancel_left₀ _ (Real.toNNReal_pos.mpr hl).ne'

theorem w414790 {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) :
    ∫ μ, (w659810 l e μ : ℝ) = l * (l * ∫ x, (e x : ℝ)) := by
  have h : ∀ μ, (w659810 l e μ : ℝ) = l * (e (μ / l) : ℝ) := fun μ => by
    simp [w659810, Real.coe_toNNReal l hl.le]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => (e x : ℝ)) l, abs_of_pos hl, smul_eq_mul]

theorem w858781 (k : ℕ) (e : ℝ → ℝ≥0) (x : ℝ) : w734125 k e x ≤ e x :=
  max_le tsub_le_self (half_le_self (by positivity))

theorem w625221 (k : ℕ) {e : ℝ → ℝ≥0} (he : Measurable e) : Measurable (w734125 k e) := by
  unfold w734125
  exact (he.sub (measurable_real_toNNReal.div_const _)).max (he.div_const _)

theorem w463491 (w : w178017) {ω : v052466} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.v753664 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.v753664 ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, w029106, hsum, hP⟩ := h X hX
  exact ⟨y, f, { hy with ht := hy.ht.trans hB }, w029106, hsum.trans he, hP⟩


end v887503
end w883580
