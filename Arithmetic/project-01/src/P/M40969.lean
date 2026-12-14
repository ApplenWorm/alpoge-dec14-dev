import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M74934
import P.M12958
import P.M18569
import P.M29018
import P.M13168
import P.M68081
import P.M11525

namespace w309431.w536585

open v790910 Matrix Complex Filter Topology Polynomial
open w353565 (w867079)
variable {ν ν' ι A A' : Type} [Fintype ν] [Fintype ν'] [Fintype ι] [AddCommGroup A] [AddCommGroup A']
  {π : (ν → ℂ) →+ A} {π' : (ν' → ℂ) →+ A'} {f : (ν → ℂ) → ι → ℂ} {P : ℂ × ℂ} {ψ α : ℂ × ℂ → A}
  {σ : RingAut ℂ}

omit [Fintype ι] in
theorem w278249 {x y : ι → ℂ} (h : w867079 x y) : w867079 y x := by
  obtain ⟨c, c0, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero c0, by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]⟩

omit [Fintype ι] in
theorem w811079 {x y z : ι → ℂ} (h : w867079 x y) (k : w867079 y z) : w867079 x z := by
  obtain ⟨c, c0, rfl⟩ := h
  obtain ⟨d, d0, rfl⟩ := k
  exact ⟨c * d, mul_ne_zero c0 d0, by rw [smul_smul]⟩

omit [Fintype ι] in
theorem w397633 {x y : ι → ℂ} (h : w867079 x y) (i : ι) : (x i)⁻¹ • x = (y i)⁻¹ • y := by
  obtain ⟨c, c0, rfl⟩ := h
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ c0, mul_one]

theorem w419005 (h : v200799 π f) (z₀ : ν → ℂ) : ∃ (i : ι) (G : (ι → ℂ) → ν → ℂ), f z₀ i ≠ 0 ∧
    AnalyticAt ℂ G ((f z₀ i)⁻¹ • f z₀) ∧ ∀ᶠ z in 𝓝 z₀, G ((f z i)⁻¹ • f z) = z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne z₀)
  replace hi : f z₀ i ≠ 0 := hi
  have w975834 : AnalyticAt ℂ f z₀ :=
    w242173.K.w605986 isOpen_univ h.diff.differentiableOn z₀ trivial
  have w465623 : AnalyticAt ℂ (fun z => f z i) z₀ := analyticAt_pi_iff.1 w975834 i
  obtain ⟨ch, hch⟩ : ∃ ch : (ν → ℂ) → ι → ℂ, ch = fun z => (f z i)⁻¹ • f z := ⟨_, rfl⟩
  have ac : AnalyticAt ℂ ch z₀ := hch ▸ (w465623.inv hi).smul w975834
  have ev : f =ᶠ[𝓝 z₀] fun z => f z i • ch z := by
    filter_upwards [w465623.continuousAt.eventually_ne hi] with z hz
    rw [hch, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have d := (w465623.differentiableAt.hasFDerivAt.fun_smul ac.differentiableAt.hasFDerivAt).congr_of_eventuallyEq ev
  have inj : LinearMap.ker (fderiv ℂ ch z₀ : (ν → ℂ) →ₗ[ℂ] ι → ℂ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    replace ht : fderiv ℂ ch z₀ t = 0 := ht
    refine h.w729444 z₀ t (fderiv ℂ (fun z => f z i) z₀ t * (f z₀ i)⁻¹) ?_
    rw [d.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ht, smul_zero, zero_add,
      ContinuousLinearMap.smulRight_apply]
    rw [hch, smul_smul]
  obtain ⟨L₀, hL⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  let L := LinearMap.toContinuousLinearMap L₀
  have w967804 : AnalyticAt ℂ (L ∘ ch) z₀ := (L.analyticAt _).comp ac
  have w444354 : HasFDerivAt (L ∘ ch) (ContinuousLinearEquiv.refl ℂ (ν → ℂ) : (ν → ℂ) →L[ℂ] ν → ℂ) z₀ := by
    refine (L.hasFDerivAt.comp z₀ ac.differentiableAt.hasFDerivAt).congr_fderiv ?_
    ext1 t
    exact LinearMap.congr_fun hL t
  have w809109 : ContDiffAt ℂ ⊤ (L ∘ ch) z₀ := w967804.contDiffAt
  have n0 : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨i, w809109.localInverse w444354 n0 ∘ L, hi, ?_, ?_⟩
  · have := (w809109.to_localInverse w444354 n0).analyticAt
    refine AnalyticAt.comp ?_ (L.analyticAt _)
    convert this using 1
    rw [hch]; rfl
  · have := (w809109.hasStrictFDerivAt' w444354 n0).eventually_left_inverse
    subst hch
    exact this

theorem v200799.w231040 (h : v200799 π f) : w946834 π := by
  obtain ⟨i, G, -, -, e⟩ := w419005 h 0
  refine eventually_nhdsWithin_iff.2 (e.mono fun z hz z0 p => z0 ?_)
  rw [w397633 ((h.inj z 0).2 (by rw [p, map_zero])) i, e.self_of_nhds] at hz
  exact hz.symm

end w309431.w536585
