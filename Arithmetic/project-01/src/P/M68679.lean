import Mathlib

set_option autoImplicit false

noncomputable section

open Topology MeasureTheory Set Filter MvPolynomial

namespace w675311.w906619

theorem w613923 (n : ℕ) (P : MvPolynomial (Fin n) ℂ) (h : P ≠ 0) : ∀ᵐ x : Fin n → ℂ, eval x P ≠ 0 := by
  induction n with
  | zero =>
    obtain ⟨c, rfl⟩ := C_surjective (Fin 0) P
    exact .of_forall fun x e => h (by rw [(eval_C c).symm.trans e, C_0])
  | succ n ih =>
    have m : MeasurableSet {p : ℂ × (Fin n → ℂ) | eval (Fin.cons p.1 p.2 : Fin (n + 1) → ℂ) P ≠ 0} :=
      (isOpen_ne_fun ((continuous_eval P).comp (by fun_prop)) continuous_const).measurableSet
    have a : ∀ᵐ p : ℂ × (Fin n → ℂ), eval (Fin.cons p.1 p.2 : Fin (n + 1) → ℂ) P ≠ 0 := by
      refine (Measure.ae_prod_iff_ae_ae m).2
        ((Measure.ae_ae_comm (p := fun y s => eval (Fin.cons y s : Fin (n + 1) → ℂ) P ≠ 0) m).2 ?_)
      filter_upwards [ih _ (Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (finSuccEquiv ℂ n).injective).2 h))] with s hs
      have q : (finSuccEquiv ℂ n P).map (eval s) ≠ 0 := fun e => hs (by
        rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, e, Polynomial.coeff_zero])
      filter_upwards [(Polynomial.finite_setOfPred_isRoot q).countable.ae_notMem volume] with y hy
      rwa [eval_eq_eval_mv_eval']
    filter_upwards [(volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).quasiMeasurePreserving.ae a] with x hx
    rw [← Fin.cons_self_tail x]
    exact hx

variable {ι : Type} [Fintype ι]

theorem v406614 (P : MvPolynomial ι ℂ) (h : P ≠ 0) : ∀ᵐ x : ι → ℂ, eval x P ≠ 0 := by
  have e := Fintype.equivFin ι
  filter_upwards [(volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℂ) (.id _)).quasiMeasurePreserving.ae
    (w613923 _ (rename e P) ((map_ne_zero_iff _ (rename_injective e e.injective)).2 h))] with x hx
  rw [eval_rename] at hx
  convert hx using 3
  funext i
  exact (congrArg x (e.symm_apply_apply i)).symm

theorem null (u : (ι → ℂ) → ι → ℂ) (Δ : MvPolynomial ι ℂ) (h : Δ ≠ 0) :
    volume {z | AnalyticAt ℂ u z ∧ (fderiv ℂ u z).det ≠ 0 ∧ eval (u z) Δ = 0} = 0 := by
  refine measure_null_of_locally_null _ fun z hz => ?_
  obtain ⟨a, d, -⟩ := hz
  have c : ContDiffAt ℂ 1 u z := a.contDiffAt
  have s : HasFDerivAt u ((fderiv ℂ u z).toContinuousLinearEquivOfDetNeZero d : (ι → ℂ) →L[ℂ] (ι → ℂ)) z := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact a.differentiableAt.hasFDerivAt
  obtain ⟨v, i, l⟩ : ∃ v : (ι → ℂ) → ι → ℂ, ContDiffAt ℂ 1 v (u z) ∧ ∀ᶠ x in 𝓝 z, v (u x) = x :=
    ⟨_, c.to_localInverse s one_ne_zero, (c.hasStrictFDerivAt' s one_ne_zero).eventually_left_inverse⟩
  refine ⟨v '' {w | ContDiffAt ℂ 1 v w ∧ eval w Δ = 0}, ?_,
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun w hw => ((hw.1.differentiableAt one_ne_zero).restrictScalars ℝ).differentiableWithinAt)
      (measure_mono_null (fun w hw => not_not.2 hw.2) (ae_iff.1 (v406614 Δ h)))⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds l,
    mem_nhdsWithin_of_mem_nhds (a.continuousAt.eventually (i.eventually (by simp))), self_mem_nhdsWithin] with x h1 h2 h3
  exact ⟨u x, ⟨h2, h3.2.2⟩, h1⟩

end w675311.w906619
