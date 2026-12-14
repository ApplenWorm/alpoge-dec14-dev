module
public import P.M71376
public import P.M92914
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

namespace w439130.w611278

open MvPolynomial Filter Topology

private theorem w056678 {σ : Type} [Fintype σ] {n : WithTop ℕ∞}
    (p : MvPolynomial σ ℂ) : ContDiff ℂ n (fun x : σ → ℂ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private theorem w908802 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) :
    w588340 F s y = ∑ i ∈ Finset.range (F.natDegree + 1), eval s (F.coeff i) * y ^ i := by
  unfold w588340
  rw [Polynomial.eval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _))]
  simp [Polynomial.coeff_map]

private theorem w274046 {d : ℕ} {n : WithTop ℕ∞}
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ n (fun p : (Fin d → ℂ) × ℂ => w588340 F p.1 p.2) := by
  simp_rw [w908802]
  exact ContDiff.sum fun i _ => ((w056678 _).comp contDiff_fst).mul (contDiff_snd.pow i)

private theorem w531860 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y t : ℂ) :
    fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => w588340 F p.1 p.2) (s, y) (0, t) =
      t * (F.map (MvPolynomial.eval s)).derivative.eval y := by
  have hF : HasFDerivAt (fun p : (Fin d → ℂ) × ℂ => w588340 F p.1 p.2)
      (fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => w588340 F p.1 p.2) (s, y)) (s, y) :=
    ((w274046 (n := 1) F).differentiable one_ne_zero _).hasFDerivAt
  have hl : HasDerivAt (fun z : ℂ => (s, z)) ((0 : Fin d → ℂ), (1 : ℂ)) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
  have h2 : HasDerivAt ((fun p : (Fin d → ℂ) × ℂ => w588340 F p.1 p.2) ∘ fun z => (s, z))
      ((F.map (MvPolynomial.eval s)).derivative.eval y) y := by
    simpa only [Function.comp_def, w588340] using
      Polynomial.hasDerivAt (F.map (MvPolynomial.eval s)) y
  have h1 := (hF.comp_hasDerivAt y hl).unique h2
  have ht : ((0 : Fin d → ℂ), t) = t • ((0 : Fin d → ℂ), (1 : ℂ)) := by simp
  rw [ht, map_smul, smul_eq_mul, h1]

private theorem w329184 {ι : Type} [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} (𝒢 : w969611 ι d) (hpres : 𝒢.v381033 P h)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → ι → ℂ) (V : Set E) (w₀ : E) (hV : IsOpen V) (hw₀ : w₀ ∈ V)
    (hΦ : ContDiffOn ℂ 1 Φ V) (hinj : Function.Injective (fderiv ℂ Φ w₀))
    (w512847 : ∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) (hdisc : eval (𝒢.v812463 (Φ w₀)) 𝒢.w739387 ≠ 0) :
    Module.finrank ℂ E ≤ d := by
  obtain ⟨-, -, -, -, -, hF, hnum, -, hsep⟩ := hpres
  have hVn : V ∈ 𝓝 w₀ := hV.mem_nhds hw₀
  have w160903 : ContDiff ℂ 1 𝒢.v812463 := contDiff_pi.2 fun j => w056678 (𝒢.coord j)
  have w597910 : ContDiff ℂ 1 (fun x : ι → ℂ => eval x 𝒢.sep) := w056678 _
  have w064575 : ContDiffAt ℂ 1 Φ w₀ := hΦ.contDiffAt hVn
  have w469143 : HasFDerivAt Φ (fderiv ℂ Φ w₀) w₀ := (w064575.differentiableAt one_ne_zero).hasFDerivAt
  set Φ' := fderiv ℂ Φ w₀
  set c : E → Fin d → ℂ := fun w => 𝒢.v812463 (Φ w)
  set σ : E → ℂ := fun w => eval (Φ w) 𝒢.sep
  set s₀ := 𝒢.v812463 (Φ w₀)
  set y₀ := eval (Φ w₀) 𝒢.sep
  have hc' : HasFDerivAt c ((fderiv ℂ 𝒢.v812463 (Φ w₀)).comp Φ') w₀ :=
    ((w160903.differentiable one_ne_zero _).hasFDerivAt).comp w₀ w469143
  set c' := (fderiv ℂ 𝒢.v812463 (Φ w₀)).comp Φ'
  have hσ' : HasFDerivAt σ ((fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ') w₀ :=
    ((w597910.differentiable one_ne_zero _).hasFDerivAt).comp w₀ w469143
  set σ' := (fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ'
  have hgd : HasFDerivAt (fun w => (c w, σ w)) (c'.prod σ') w₀ := hc'.prodMk hσ'
  have w798985 : Function.Injective c' := by
    rw [injective_iff_map_eq_zero]
    intro v w573381
    set G := fun p : (Fin d → ℂ) × ℂ => w588340 𝒢.eqn p.1 p.2 with w281082
    have hG : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
      ((w274046 (n := 1) 𝒢.eqn).differentiable one_ne_zero _).hasFDerivAt
    have h1 := hG.comp w₀ hgd
    have h0 : HasFDerivAt (G ∘ fun w => (c w, σ w)) (0 : E →L[ℂ] ℂ) w₀ :=
      (hasFDerivAt_const (0 : ℂ) w₀).congr_of_eventuallyEq
        (eventually_of_mem hVn fun w hw => hF _ (w512847 w hw))
    have h2 := congrArg (fun L : E →L[ℂ] ℂ => L v) (h1.unique h0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, w573381,
      zero_apply] at h2
    rw [w281082, w531860] at h2
    have w197245 : (𝒢.eqn.map (MvPolynomial.eval s₀)).derivative.eval y₀ ≠ 0 :=
      (hsep _ hdisc).eval₂_derivative_ne_zero (RingHom.id ℂ) (hF _ (w512847 w₀ hw₀))
    have w346909 : σ' v = 0 := (mul_eq_zero.1 h2).resolve_right w197245
    apply hinj
    rw [map_zero]
    funext i
    set w452882 := fun p : (Fin d → ℂ) × ℂ => w588340 (𝒢.w136368 i) p.1 p.2
    have w498175 : HasFDerivAt w452882 (fderiv ℂ w452882 (s₀, y₀)) (s₀, y₀) :=
      ((w274046 (n := 1) (𝒢.w136368 i)).differentiable one_ne_zero _).hasFDerivAt
    have hR := w498175.comp w₀ hgd
    have hD : HasFDerivAt (fun w => eval (c w) 𝒢.w739387)
        ((fderiv ℂ (fun s : Fin d → ℂ => eval s 𝒢.w739387) s₀).comp c') w₀ :=
      (((w056678 (n := 1) 𝒢.w739387).differentiable one_ne_zero _).hasFDerivAt).comp
        w₀ hc'
    have hL := hD.mul (hasFDerivAt_pi'.1 w469143 i)
    have heq : (fun w => eval (c w) 𝒢.w739387 * Φ w i) =ᶠ[𝓝 w₀] fun w => w452882 (c w, σ w) := by
      filter_upwards [hD.continuousAt.eventually_ne hdisc, hVn] with w w721472 hwV
      exact (hnum _ (w512847 w hwV) w721472).2 i
    have h3 := congrArg (fun L : E →L[ℂ] ℂ => L v) ((hL.congr_of_eventuallyEq heq.symm).unique hR)
    simp only [add_apply, smul_apply, Prod.mk_zero_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, w573381, w346909, map_zero, smul_eq_mul, mul_zero,
      add_zero] at h3
    simpa using (mul_eq_zero.1 h3).resolve_left hdisc
  simpa using LinearMap.finrank_le_finrank_of_injective (f := (c' : E →ₗ[ℂ] Fin d → ℂ)) w798985

public theorem w428374 : w365381 := by
  intro ι _ P h d 𝒢 hP hpres E _ _ _ Φ V w₀ hV hw₀ hΦ hinj w512847 hcov
  have hfc : ContinuousOn (fderiv ℂ Φ) V := hΦ.continuousOn_fderiv_of_isOpen hV le_rfl
  have hU : V ∩ {w | Function.Injective (fderiv ℂ Φ w)} ∈ 𝓝 w₀ :=
    inter_mem (hV.mem_nhds hw₀) ((hfc.continuousAt (hV.mem_nhds hw₀)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds hinj))
  obtain ⟨O, hO, hsub⟩ := hcov _ hU
  obtain ⟨x, w538510, w859824, hxd⟩ := mem_closure_iff_nhds.1
    (w766040 ι P h d 𝒢 hP hpres (w512847 w₀ hw₀)) O hO
  obtain ⟨w, ⟨hwV, w733756⟩, rfl⟩ := hsub ⟨w859824, w538510⟩
  exact w329184 𝒢 hpres Φ V w hV hwV hΦ w733756 w512847 hxd

end w439130.w611278
