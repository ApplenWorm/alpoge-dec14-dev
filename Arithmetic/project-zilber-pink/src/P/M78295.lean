module
public import P.M81803
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul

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

private theorem w514639 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s₀ : Fin d → ℂ) (y₀ : ℂ) (hsep : (F.map (MvPolynomial.eval s₀)).Separable)
    (w432456 : w588340 F s₀ y₀ = 0) :
    ∃ W ∈ 𝓝 (s₀, y₀), ∀ p ∈ W, ∀ q ∈ W, p.1 = q.1 → w588340 F p.1 p.2 = 0 →
      w588340 F q.1 q.2 = 0 → p = q := by
  set G := fun p : (Fin d → ℂ) × ℂ => w588340 F p.1 p.2 with w281082
  set Ψ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun p => (p.1, G p)
  have hG : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
    ((w274046 (n := 1) F).differentiable one_ne_zero _).hasFDerivAt
  set L := (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ).prod (fderiv ℂ G (s₀, y₀))
  have hΨ : HasFDerivAt Ψ L (s₀, y₀) := hasFDerivAt_fst.prodMk hG
  have w197245 : (F.map (MvPolynomial.eval s₀)).derivative.eval y₀ ≠ 0 :=
    hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) w432456
  have w041251 : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, t⟩ hw
    have hu : u = 0 := congrArg Prod.fst hw
    subst hu
    have h2 : fderiv ℂ G (s₀, y₀) (0, t) = 0 := congrArg Prod.snd hw
    rw [w281082, w531860] at h2
    simp [(mul_eq_zero.1 h2).resolve_right w197245]
  let e := ((L : (Fin d → ℂ) × ℂ →ₗ[ℂ] (Fin d → ℂ) × ℂ).linearEquivOfInjective w041251
    rfl).toContinuousLinearEquiv
  have he : (e : (Fin d → ℂ) × ℂ →L[ℂ] (Fin d → ℂ) × ℂ) = L :=
    ContinuousLinearMap.ext fun _ => rfl
  have hc : ContDiff ℂ 1 Ψ := contDiff_fst.prodMk (w274046 F)
  have hs : HasStrictFDerivAt Ψ (e : (Fin d → ℂ) × ℂ →L[ℂ] (Fin d → ℂ) × ℂ) (s₀, y₀) :=
    hc.contDiffAt.hasStrictFDerivAt' (he ▸ hΨ) one_ne_zero
  refine ⟨(hs.toOpenPartialHomeomorph Ψ).source,
    (hs.toOpenPartialHomeomorph Ψ).open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source,
    fun p hp q hq h1 hp0 w190203 => (hs.toOpenPartialHomeomorph Ψ).injOn hp hq ?_⟩
  show Ψ p = Ψ q
  exact Prod.ext h1 (hp0.trans w190203.symm)

public theorem w168237 : w816565 := by
  intro ι _ P h d 𝒢 hpres E _ _ _ hdim Φ V w₀ hV hw₀ hΦ hinj w512847 hdisc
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
    simp only [add_apply, smul_apply, Prod.mk_zero_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply,
      w573381, w346909, map_zero, smul_eq_mul, mul_zero, add_zero] at h3
    simpa using (mul_eq_zero.1 h3).resolve_left hdisc
  have hle : Module.finrank ℂ E ≤ d := by
    simpa using LinearMap.finrank_le_finrank_of_injective (f := (c' : E →ₗ[ℂ] Fin d → ℂ)) w798985
  let e := ((c' : E →ₗ[ℂ] Fin d → ℂ).linearEquivOfInjective w798985
    (by simp only [Module.finrank_fin_fun]; omega)).toContinuousLinearEquiv
  have he : (e : E →L[ℂ] Fin d → ℂ) = c' := ContinuousLinearMap.ext fun _ => rfl
  have w970366 : ContDiffAt ℂ 1 c w₀ := w160903.contDiffAt.comp w₀ w064575
  have hcs : HasStrictFDerivAt c (e : E →L[ℂ] Fin d → ℂ) w₀ :=
    w970366.hasStrictFDerivAt' (he ▸ hc') one_ne_zero
  obtain ⟨W, hW, w527015⟩ := w514639 𝒢.eqn s₀ y₀ (hsep _ hdisc) (hF _ (w512847 w₀ hw₀))
  set U := V ∩ (fun w => (c w, σ w)) ⁻¹' W
  have hU : U ∈ 𝓝 w₀ := inter_mem hVn (hgd.continuousAt.preimage_mem_nhds hW)
  have hN : c '' U ∈ 𝓝 s₀ := by
    rw [← hcs.map_nhds_eq_of_equiv]
    exact image_mem_map hU
  have hxd : ContinuousAt (fun x : ι → ℂ => eval (𝒢.v812463 x) 𝒢.w739387) (Φ w₀) :=
    ((w056678 (n := 1) 𝒢.w739387).continuous.comp w160903.continuous).continuousAt
  refine ⟨((fun x => (𝒢.v812463 x, eval x 𝒢.sep)) ⁻¹' W ∩ 𝒢.v812463 ⁻¹' (c '' U)) ∩
      {x | eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0},
    inter_mem (inter_mem
      ((w160903.continuous.prodMk w597910.continuous).continuousAt.preimage_mem_nhds hW)
      (w160903.continuous.continuousAt.preimage_mem_nhds hN)) (hxd.eventually_ne hdisc), ?_⟩
  rintro x ⟨w859824, ⟨hxW, w254376⟩, hxd⟩
  obtain ⟨w, ⟨hwV, w293587⟩, w351557⟩ := w254376
  have hpq := w527015 _ hxW _ w293587 w351557.symm (hF x w859824) (hF _ (w512847 w hwV))
  have hs : eval x 𝒢.sep = eval (Φ w) 𝒢.sep := congrArg Prod.snd hpq
  have w053284 : 𝒢.v812463 (Φ w) = 𝒢.v812463 x := w351557
  refine ⟨w, hwV, funext fun i => ?_⟩
  have e1 := (hnum x w859824 hxd).2 i
  have e2 := (hnum (Φ w) (w512847 w hwV) (w053284 ▸ hxd)).2 i
  rw [w053284, ← hs, ← e1] at e2
  exact mul_left_cancel₀ hxd e2

end w439130.w611278
