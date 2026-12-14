module
public import P.M51505

@[expose] public section

namespace w439130.v262029.v131027

open MvPolynomial UpperHalfPlane

namespace w967545

theorem w507823 {d : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsWeightedHomogeneous ![4, 6] d)
    (a : Fin 2 → ℂ) (μ : ℂ) :
    eval (fun i => μ ^ (![4, 6] : Fin 2 → ℕ) i * a i) P = μ ^ d * eval a P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : ∑ i ∈ m.support, (![4, 6] : Fin 2 → ℕ) i * m i = d := by
    rw [← hP (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul, mul_comm]
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem w679935 (P : MvPolynomial (Fin 2) ℂ) (x : ℍ × ℂ) :
    aeval ![w238596 4 ModularForm.E₄, w238596 6 ModularForm.E₆] P x =
      eval (fun i => (![w238596 4 ModularForm.E₄, w238596 6 ModularForm.E₆] : Fin 2 → ℍ × ℂ → ℂ) i x) P := by
  change Pi.evalAlgHom ℂ (fun _ : ℍ × ℂ => ℂ) x (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval, ← coe_aeval_eq_eval]
  rfl

theorem w616576 {w : ℕ} {f : ℍ → ℂ} {P : MvPolynomial (Fin 2) ℂ}
    (hP : P.IsWeightedHomogeneous ![4, 6] w)
    (hf : ∀ τ, f τ = eval ![ModularForm.E₄ τ, ModularForm.E₆ τ] P) :
    w238596 w f = aeval ![w238596 4 ModularForm.E₄, w238596 6 ModularForm.E₆] P := by
  funext x
  have w573381 : (fun i => (![w238596 4 ModularForm.E₄, w238596 6 ModularForm.E₆] : Fin 2 → ℍ × ℂ → ℂ) i x) =
      fun i => x.2 ^ (![4, 6] : Fin 2 → ℕ) i * ![ModularForm.E₄ x.1, ModularForm.E₆ x.1] i := by
    funext i
    fin_cases i <;> rfl
  rw [w679935, w573381, w507823 hP, w238596, hf]

end w967545

open w967545 in
theorem w193417 : w967545 := by
  intro hLP w140992 N ι _ k g hN F hF hinv
  obtain ⟨W, f, hFf⟩ := w140992 N ι k g hN F hF hinv
  have w839783 : F = ∑ w ∈ Finset.range (W + 1), w238596 w (f w) := by
    funext x
    rw [hFf x, Finset.sum_apply]
    rfl
  rw [w839783, ← Matrix.range_cons_cons_empty (w238596 4 ModularForm.E₄) (w238596 6 ModularForm.E₆) ![],
    Algebra.adjoin_range_eq_range_aeval]
  refine Subalgebra.sum_mem _ fun w _ => ?_
  obtain ⟨P, hP, hPf⟩ := hLP w (f w)
  exact ⟨P, (w616576 hP hPf).symm⟩

end w439130.v262029.v131027
