import P.M99354
import P.M23399
import P.M98879
set_option autoImplicit false

noncomputable section
open Filter Topology
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace w675311.w776185
namespace w237851
variable {m n N : ℕ} {p : E n → E N} {τ : E m → E n} {q : E m → E N} {y : E m}

theorem v537254 (h : w566318 p (τ y)) (hq : AnalyticAt ℂ q y) (q0 : q y ≠ 0) (w525304 : ContinuousAt τ y)
    (e : ∀ᶠ z in 𝓝 y, ∃ t : ℂ, q z = t • p (τ z)) :
    AnalyticAt ℂ τ y ∧ ∃ s : E m → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p (τ z) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (w778853.nz h)
  have c' : ContinuousAt (fun z => p (τ z) i) y := (continuous_apply i).continuousAt.comp (h.1.continuousAt.comp w525304)
  obtain ⟨r, hr⟩ : ∃ r : E m → ℂ, r = fun z => q z i / p (τ z) i := ⟨_, rfl⟩
  have rc : ContinuousAt r y := hr ▸ ((continuous_apply i).continuousAt.comp hq.continuousAt).div c' hi
  have w485201 : ∀ᶠ z in 𝓝 y, r z • p (τ z) = q z := by
    filter_upwards [e, c'.eventually_ne hi] with z ⟨t, ht⟩ n0
    have : r z = t := by
      rw [hr]
      show q z i / _ = t
      rw [ht, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ n0]
    rw [this]
    exact ht.symm
  have w575353 : r y ≠ 0 := fun z => q0 (by rw [← w485201.self_of_nhds, z, zero_smul])
  have a := w778853.lift (F := fun u : ℂ × E n => u.1 • p u.2) (g := fun z => (r z, τ z))
    (analyticAt_fst.smul (h.1.comp_of_eq analyticAt_snd rfl)) ?_ (rc.prodMk w525304) hq w485201
  · exact ⟨analyticAt_snd.comp a, r, analyticAt_fst.comp a, (rc.eventually_ne w575353).and (w485201.mono fun _ => Eq.symm)⟩
  intro v w573381
  have d := (hasFDerivAt_fst (𝕜 := ℂ) (p := (r y, τ y))).smul
    (HasFDerivAt.comp (r y, τ y) (f := Prod.snd) h.1.differentiableAt.hasFDerivAt hasFDerivAt_snd)
  have := h.2 v.1 (r y • v.2) (by
    rw [map_smul, add_comm]
    exact (congrArg (· v) d.fderiv).symm.trans w573381)
  exact Prod.ext this.1 ((smul_eq_zero.1 this.2).resolve_left w575353)

open w214124 in
theorem v833398 (h : w566318 p (τ y)) (hq : AnalyticAt ℂ q y) (hτ : AnalyticAt ℂ τ y)
    (t : ∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), q z = a • p (τ z) + fderiv ℂ p (τ z) u) :
    AnalyticAt ℂ (fun z => w142141 p (fun _ => q z) (τ z)) y := by
  have hp : AnalyticAt ℂ (fun z => p (τ z)) y := h.1.comp hτ
  let M : E m → w427199 n := fun z => Matrix.of fun j l => w387038 (p (τ y)) (p (τ z)) (v078156 p (τ y) l) (v078156 p (τ z) j)
  have hM : ∀ i j, ContDiffAt ℂ ω (M · i j) y := fun i j =>
    w270251 hp (nz h) (f := fun z => v078156 p (τ z) i) ((w789574 h.1 i).comp hτ) _
  have d : (M y).det ≠ 0 := v409239 h
  have a : ContDiffAt ℂ ω (fun z => (fun l => w387038 (p (τ y)) (p (τ z)) (v078156 p (τ y) l) (q z)) ᵥ* (M z)⁻¹) y :=
    contDiffAt_pi.2 (w971404 hM d (b := fun z l => w387038 (p (τ y)) (p (τ z)) (v078156 p (τ y) l) (q z)) fun l => w270251 hp (nz h) hq _)
  refine a.analyticAt.congr ?_
  filter_upwards [t, hτ.continuousAt.eventually (w214124.ev h), (w657422 hM).continuousAt.eventually_ne d,
    (w583804 (p (τ y)) hp).continuousAt.eventually_ne (w210725 (nz h)).ne'] with z ⟨c, u, e⟩ i d r
  refine ((w951490 d _ u).2 (funext fun l => ?_)).trans ((w951490 (v409239 i) _ u).2 (funext fun l => ?_)).symm
  · rw [e]
    exact w263707 r _ _ c u
  · show w815918 (p (τ z)) (q z) _ = _
    rw [e]
    exact w263707 (w210725 (nz i)).ne' _ _ c u

end w237851

theorem w122413 : w313805 → w889430 → w355541 := fun _ _ _ _ _ _ _ _ _ h hq =>
  ⟨fun w525304 q0 e => w237851.v537254 h hq q0 w525304 (((hq.continuousAt.eventually_ne q0).and e).mono fun _ a => w778853.v870094 a.1 a.2),
    w237851.v833398 h hq⟩

end w675311.w776185
