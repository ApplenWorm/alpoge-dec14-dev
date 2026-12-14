module
public import P.M48366
public import P.M69737

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w185988

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017} {sc : w816080}

theorem w801646 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q a) (θ : ℝ≥0) :
    w817216 sc.n a (fun m μ => min (a m μ) θ) =
      w081091 sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) := by
  have hm : ∀ m, Measurable (a m) := J.w321324.1
  have h1 := J.le_one
  have hs := J.supp
  have hmb : ∀ m, Measurable fun μ => min (a m μ) θ := fun m => (hm m).min measurable_const
  have hb1 : ∀ m μ, min (a m μ) θ ≤ 1 := fun m μ => (min_le_left _ _).trans (h1 m μ)
  have hbs : ∀ m μ, min (a m μ) θ ≠ 0 → 1 < μ ∧ μ < sc.lo := fun m μ h =>
    hs m μ fun h0 => h (by simp [h0])
  unfold w817216 w081091
  beta_reduce
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have w170127 := w147576.w227369 hm hm h1 h1 hs m
  have w434517 := w147576.w227369 hmb hmb hb1 hb1 hbs m
  have w868484 := w147576.w227369 hm hmb h1 hb1 hs m
  have w399631 : Integrable (fun μ : ℝ => (a m μ : ℝ) * a m μ / μ + ((min (a m μ) θ : ℝ≥0) : ℝ) * (min (a m μ) θ : ℝ≥0) / μ)
      (volume.restrict (Set.Ioi 0)) := w170127.add w434517
  have w514551 : Integrable (fun μ : ℝ => 2 * ((a m μ : ℝ) * (min (a m μ) θ : ℝ≥0) / μ))
      (volume.restrict (Set.Ioi 0)) := w868484.const_mul 2
  rw [← integral_add w170127 w434517, ← integral_const_mul, ← integral_sub w399631 w514551]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  rcases le_total (a m μ) θ with h | h
  · simp only [min_eq_left h, tsub_eq_zero_of_le h, NNReal.coe_zero]
    ring
  · simp only [min_eq_right h, NNReal.coe_sub h]
    ring

end w920300.w648824.w185988
