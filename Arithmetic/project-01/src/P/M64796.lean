import Mathlib

set_option autoImplicit false

open MvPolynomial Filter Topology
open scoped ContDiff

namespace w675311.w776185.w778853

theorem v563462 {σ : Type} {P : MvPolynomial σ ℂ} {m : ℕ} (h : P.IsHomogeneous m) (c : ℂ) (x : σ → ℂ) :
    eval (c • x) P = c ^ m * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = m := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem lift {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z] {F : Y → Z} {g : X → Y} {f : X → Z} {x : X}
    (hF : AnalyticAt ℂ F (g x)) (inj : ∀ v, fderiv ℂ F (g x) v = 0 → v = 0) (gc : ContinuousAt g x) (h : AnalyticAt ℂ f x)
    (e : ∀ᶠ y in 𝓝 x, F (g y) = f y) : AnalyticAt ℂ g x := by
  have := FiniteDimensional.complete ℂ Y
  obtain ⟨Λ, hΛ⟩ := (fderiv ℂ F (g x)).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 inj)
  let L := LinearMap.toContinuousLinearMap Λ
  have a : ContDiffAt ℂ ω (L ∘ F) (g x) := ((L.analyticAt _).comp hF).contDiffAt
  have d : HasFDerivAt (L ∘ F) ((ContinuousLinearEquiv.refl ℂ Y : Y ≃L[ℂ] Y) : Y →L[ℂ] Y) (g x) :=
    (L.hasFDerivAt.comp _ hF.differentiableAt.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hΛ v)
  have i := (a.to_localInverse d (by simp)).analyticAt
  have l := (a.hasStrictFDerivAt' d (by simp)).eventually_left_inverse
  have e0 : (L ∘ f) x = (L ∘ F) (g x) := congrArg L e.self_of_nhds.symm
  refine (AnalyticAt.comp_of_eq i ((L.analyticAt _).comp h) e0).congr ?_
  filter_upwards [e, gc.eventually l] with y e1 e2
  refine Eq.trans ?_ e2
  simp only [Function.comp_apply, e1]
  rfl

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]

theorem v537254 {ι : Type} [Fintype ι] {p p' : X → ι → ℂ} {τ : X → X} {y₀ : X} (h : AnalyticAt ℂ p y₀) (h0 : p y₀ ≠ 0) (h' : AnalyticAt ℂ p' (τ y₀))
    (k : ∀ (a : ℂ) (w : X), a • p' (τ y₀) + fderiv ℂ p' (τ y₀) w = 0 → a = 0 ∧ w = 0) (w525304 : ContinuousAt τ y₀)
    (e : ∀ᶠ y in 𝓝 y₀, ∃ t : ℂ, p y = t • p' (τ y)) :
    AnalyticAt ℂ τ y₀ ∧ ∃ r : X → ℂ, AnalyticAt ℂ r y₀ ∧ r y₀ ≠ 0 ∧ ∀ᶠ y in 𝓝 y₀, p y = r y • p' (τ y) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (show p' (τ y₀) ≠ 0 from fun z => one_ne_zero (k 1 0 (by simp [z])).1)
  have c' : ContinuousAt (fun y => p' (τ y) i) y₀ := (continuous_apply i).continuousAt.comp (h'.continuousAt.comp w525304)
  obtain ⟨r, hr⟩ : ∃ r : X → ℂ, r = fun y => p y i / p' (τ y) i := ⟨_, rfl⟩
  have rc : ContinuousAt r y₀ := hr ▸ ((continuous_apply i).continuousAt.comp h.continuousAt).div c' hi
  have w485201 : ∀ᶠ y in 𝓝 y₀, r y • p' (τ y) = p y := by
    filter_upwards [e, c'.eventually_ne hi] with y ⟨t, ht⟩ n0
    have : r y = t := by
      rw [hr]
      show p y i / _ = t
      rw [ht, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ n0]
    rw [this]
    exact ht.symm
  have w575353 : r y₀ ≠ 0 := fun z => h0 (by rw [← w485201.self_of_nhds, z, zero_smul])
  have a := lift (F := fun q : ℂ × X => q.1 • p' q.2) (g := fun y => (r y, τ y))
    (analyticAt_fst.smul (h'.comp_of_eq analyticAt_snd rfl)) ?_ (rc.prodMk w525304) h w485201
  · exact ⟨analyticAt_snd.comp a, r, analyticAt_fst.comp a, w575353, w485201.mono fun _ => Eq.symm⟩
  intro v w573381
  have d := (hasFDerivAt_fst (𝕜 := ℂ) (p := (r y₀, τ y₀))).smul
    (HasFDerivAt.comp (r y₀, τ y₀) (f := Prod.snd) h'.differentiableAt.hasFDerivAt hasFDerivAt_snd)
  have := k v.1 (r y₀ • v.2) (by
    rw [map_smul, add_comm]
    exact (congrArg (· v) d.fderiv).symm.trans w573381)
  exact Prod.ext this.1 ((smul_eq_zero.1 this.2).resolve_left w575353)

theorem v814383 [NormedAddCommGroup Z] [NormedSpace ℂ Z] {p p' : X → Z} {τ : X → X} {r : X → ℂ} {y : X}
    (k : ∀ (a : ℂ) (w : X), a • p y + fderiv ℂ p y w = 0 → a = 0 ∧ w = 0) (h' : AnalyticAt ℂ p' (τ y)) (a : AnalyticAt ℂ τ y)
    (b : AnalyticAt ℂ r y) (w575353 : r y ≠ 0) (e : ∀ᶠ z in 𝓝 y, p z = r z • p' (τ z)) (w : Z) :
    (∃ (a : ℂ) (u : X), w = a • p' (τ y) + fderiv ℂ p' (τ y) u) ↔ ∃ (a : ℂ) (u : X), w = a • p y + fderiv ℂ p y u := by
  have e0 := e.self_of_nhds
  have d : ∀ u, fderiv ℂ p y u = r y • fderiv ℂ p' (τ y) (fderiv ℂ τ y u) + fderiv ℂ r y u • p' (τ y) := fun u => by
    rw [((b.differentiableAt.hasFDerivAt.smul (h'.differentiableAt.hasFDerivAt.comp y a.differentiableAt.hasFDerivAt)).congr_of_eventuallyEq e).fderiv]
    rfl
  have inj : Function.Injective (fderiv ℂ τ y).toLinearMap := (injective_iff_map_eq_zero _).2 fun u hu =>
    (k (-(fderiv ℂ r y u / r y)) u (by
      rw [d, show fderiv ℂ τ y u = 0 from hu, e0, smul_smul, neg_mul, div_mul_cancel₀ _ w575353]
      simp)).2
  constructor
  · rintro ⟨a, u, rfl⟩
    obtain ⟨u, rfl⟩ : ∃ v, fderiv ℂ τ y v = u := LinearMap.injective_iff_surjective.1 inj u
    refine ⟨(a - fderiv ℂ r y u / r y) / r y, (r y)⁻¹ • u, ?_⟩
    rw [map_smul, d, e0, smul_smul, div_mul_cancel₀ _ w575353, smul_add, smul_smul, inv_mul_cancel₀ w575353, one_smul, smul_smul, sub_smul, div_eq_inv_mul]
    abel
  · rintro ⟨a, u, rfl⟩
    refine ⟨a * r y + fderiv ℂ r y u, r y • fderiv ℂ τ y u, ?_⟩
    rw [d, e0, map_smul]
    module

end w675311.w776185.w778853
