import Mathlib
import P.M24072
set_option autoImplicit false
noncomputable section
namespace w810138.w468798
open Filter Topology

theorem w291487 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : E → F) (a : E) (e : E ≃L[ℂ] F) (hf : AnalyticAt ℂ f a)
    (hd : fderiv ℂ f a = (e : E →L[ℂ] F)) :
    ∃ ψ : F → E, AnalyticAt ℂ ψ (f a) ∧ (∀ᶠ y in 𝓝 a, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f a), f (ψ z) = z := by
  have hs : HasStrictFDerivAt f (e : E →L[ℂ] F) a := hd ▸ hf.hasStrictFDerivAt
  obtain ⟨p, hp⟩ := hf
  refine ⟨hs.localInverse f e a, ?_, hs.eventually_left_inverse, hs.eventually_right_inverse⟩
  have h1 : p 1 = (continuousMultilinearCurryFin1 ℂ E F).symm e := by
    rw [← hd, hp.fderiv_eq]; simp
  exact ⟨_, (hs.toOpenPartialHomeomorph f).hasFPowerSeriesAt_symm
    hs.mem_toOpenPartialHomeomorph_source hp h1⟩

theorem w582396 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (f : E → E) (a : E) (hf : AnalyticAt ℂ f a) (hi : Function.Injective (fderiv ℂ f a)) :
    ∃ ψ : E → E, AnalyticAt ℂ ψ (f a) ∧ (∀ᶠ y in 𝓝 a, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f a), f (ψ z) = z := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let e : E ≃L[ℂ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℂ f a : E →ₗ[ℂ] E) hi).toContinuousLinearEquiv
  exact w291487 f a e hf (by ext x; rfl)

theorem w447905 : w218678 := by
  intro κ _ φ v hφ hi
  exact w582396 φ v hφ hi

theorem w518786 {d : Type} [Fintype d] (c : MvPolynomial d ℂ) (w : d → ℂ) :
    AnalyticAt ℂ (fun w : d → ℂ => MvPolynomial.eval w c) w := by
  induction c using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun w : d → ℂ => w i) w :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt w
    simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul hi

theorem w622165 {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (q : (d → ℂ) × ℂ) :
    AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => w634623 P q.1 q.2) q := by
  have h : (fun q : (d → ℂ) × ℂ => w634623 P q.1 q.2) = fun q =>
      ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i := by
    funext q
    simp only [w634623, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [h]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := q) (Finset.range (P.natDegree + 1))
    (f := fun i (q : (d → ℂ) × ℂ) => MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i)
    (fun i _ => ((w518786 (P.coeff i) q.1).comp analyticAt_fst).mul (analyticAt_snd.pow i))
  convert this using 1
  funext q
  simp [Finset.sum_apply]

theorem w204557 : v458626 := by
  intro d _ P w579066 w253539 h0 h1
  have w104645 := w622165 P
  have w135244 : AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => (q.1, w634623 P q.1 q.2)) (w579066, w253539) :=
    analyticAt_fst.prod (w104645 _)
  have hL := (w104645 (w579066, w253539)).differentiableAt.hasFDerivAt
  have w469143 := (hasFDerivAt_fst (𝕜 := ℂ) (p := (w579066, w253539))).prodMk hL
  have hcomp : (fderiv ℂ (fun q : (d → ℂ) × ℂ => w634623 P q.1 q.2) (w579066, w253539)).comp
      (ContinuousLinearMap.inr ℂ (d → ℂ) ℂ) =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (w634623 (Polynomial.derivative P) w579066 w253539) := by
    have A := hL.comp w253539 (hasFDerivAt_prodMk_right w579066 w253539)
    have B := ((Polynomial.map (MvPolynomial.eval w579066) P).hasDerivAt w253539).hasFDerivAt
    refine A.unique ?_
    have e1 : ((fun q : (d → ℂ) × ℂ => w634623 P q.1 q.2) ∘ fun y : ℂ => (w579066, y)) =
        fun y => (Polynomial.map (MvPolynomial.eval w579066) P).eval y := by
      funext y; rfl
    have e2 : w634623 (Polynomial.derivative P) w579066 w253539 =
        (Polynomial.map (MvPolynomial.eval w579066) P).derivative.eval w253539 := by
      simp only [w634623, Polynomial.derivative_map]
    rw [e1, e2]
    exact B
  have hinj : Function.Injective
      (fderiv ℂ (fun q : (d → ℂ) × ℂ => (q.1, w634623 P q.1 q.2)) (w579066, w253539)) := by
    rw [w469143.fderiv, injective_iff_map_eq_zero]
    intro v w573381
    have hv1 : v.1 = 0 := congrArg Prod.fst w573381
    have w291978 : (fderiv ℂ (fun q : (d → ℂ) × ℂ => w634623 P q.1 q.2) (w579066, w253539)) v = 0 :=
      congrArg Prod.snd w573381
    have hv' : v = (0, v.2) := Prod.ext hv1 rfl
    have h3 := congrArg (fun L : ℂ →L[ℂ] ℂ => L v.2) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul] at h3
    rw [← hv', w291978] at h3
    have h4 : v.2 = 0 := by
      rcases mul_eq_zero.1 h3.symm with h | h
      · exact h
      · exact absurd h h1
    exact Prod.ext hv1 h4
  obtain ⟨ψ, w136307, hleft, hright⟩ := w582396 _ (w579066, w253539) w135244 hinj
  have w120671 : ((w579066, (0 : ℂ)) : (d → ℂ) × ℂ) =
      (fun q : (d → ℂ) × ℂ => (q.1, w634623 P q.1 q.2)) (w579066, w253539) := by
    simp [h0]
  have w350121 : AnalyticAt ℂ ψ (w579066, 0) := by rw [w120671]; exact w136307
  have w190372 : ∀ᶠ z in 𝓝 ((w579066, 0) : (d → ℂ) × ℂ), ((ψ z).1, w634623 P (ψ z).1 (ψ z).2) = z := by
    rw [w120671]; exact hright
  have w246726 : AnalyticAt ℂ (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) w579066 :=
    analyticAt_id.prod analyticAt_const
  refine ⟨fun w => (ψ (w, 0)).2, analyticAt_snd.comp (w350121.comp_of_eq w246726 rfl), ?_, ?_, ?_⟩
  · have w783849 : ψ (w579066, 0) = (w579066, w253539) := by
      rw [w120671]; exact hleft.self_of_nhds
    show (ψ (w579066, 0)).2 = w253539
    rw [w783849]
  · have ht : Tendsto (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) (𝓝 w579066) (𝓝 (w579066, 0)) :=
      w246726.continuousAt.tendsto
    filter_upwards [ht.eventually w190372] with w hw
    have hw1 : (ψ (w, 0)).1 = w := congrArg Prod.fst hw
    have w503105 : w634623 P (ψ (w, 0)).1 (ψ (w, 0)).2 = 0 := congrArg Prod.snd hw
    rw [hw1] at w503105
    exact w503105
  · filter_upwards [hleft] with q hq w158248
    have hq' : ψ (q.1, 0) = q := by rw [← w158248]; exact hq
    exact (congrArg Prod.snd hq').symm

end w810138.w468798
