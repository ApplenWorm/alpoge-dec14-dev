module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428

namespace w780297

open MvPolynomial

theorem w840637 (n : ℕ) (F : MvPolynomial (Fin 2) ℝ) (m : Fin 2 →₀ ℕ) :
    ∃ r : ℝ, r ≠ 0 ∧ ((pderiv 0)^[n] F).coeff m = F.coeff (m + Finsupp.single 0 n) * r := by
  induction n generalizing F with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr, hcoeff⟩ := ih (pderiv 0 F)
    refine ⟨((((m + Finsupp.single 0 n : Fin 2 →₀ ℕ) 0 : ℕ) : ℝ) + 1) * r,
      mul_ne_zero (by positivity) hr, ?_⟩
    rw [Function.iterate_succ_apply, hcoeff, coeff_pderiv, add_assoc, ← Finsupp.single_add]
    ring

theorem v626171 (h : MvPolynomial (Fin 2) ℝ) (s t : ℝ) :
    eval ![s, t] h = ∑ m ∈ h.support, h.coeff m * s ^ m 0 * t ^ m 1 := by
  rw [eval_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem w444269 (h : MvPolynomial (Fin 2) ℝ) {m₀ : Fin 2 →₀ ℕ} (hm₀ : m₀ ∈ h.support) (s t : ℝ) :
    eval ![s, t] h = h.coeff m₀ * s ^ m₀ 0 * t ^ m₀ 1 +
      ∑ m ∈ (h.support.erase m₀).filter (fun m => m 0 = 0), h.coeff m * t ^ m 1 +
      ∑ m ∈ (h.support.erase m₀).filter (fun m => ¬ m 0 = 0), h.coeff m * s ^ m 0 * t ^ m 1 := by
  have w494584 : ∑ m ∈ (h.support.erase m₀).filter (fun m => m 0 = 0),
      h.coeff m * s ^ m 0 * t ^ m 1 =
      ∑ m ∈ (h.support.erase m₀).filter (fun m => m 0 = 0), h.coeff m * t ^ m 1 :=
    Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2, pow_zero, mul_one]
  rw [v626171, ← Finset.add_sum_erase _ _ hm₀,
    ← Finset.sum_filter_add_sum_filter_not _ (fun m => m 0 = 0), w494584, add_assoc]

end w780297

end w439130.v648205.w626428
