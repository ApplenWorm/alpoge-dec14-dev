import Mathlib
import P.M98368

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology

namespace w099071.P.w400059

open w099071.P

theorem w423023 (e e' : ℕ+) (f : v129527) : w444202 e (w444202 e' f) = w444202 (e * e') f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ (e' : ℕ)) ∘ fun t : ℂ => t ^ (e : ℕ) : ℂ → ℂ) : w400965) =
    ((g ∘ fun t : ℂ => t ^ ((e * e' : ℕ+) : ℕ) : ℂ → ℂ) : w400965)
  congr 1
  funext t
  simp only [Function.comp, PNat.mul_coe, ← pow_mul]

theorem w661931 {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), h z ≠ 0 :=
  hh.continuousAt.eventually_ne h0

noncomputable def mk (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) : v129527 := ⟨(h : w400965), h, hh, rfl⟩

theorem w842674 {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) : IsUnit (mk h hh) := by
  refine isUnit_iff_exists_inv.mpr ⟨mk h⁻¹ (hh.inv h0), ?_⟩
  apply Subtype.ext
  show ((h * h⁻¹ : ℂ → ℂ) : w400965) = ((fun _ => (1 : ℂ) : ℂ → ℂ) : w400965)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [w661931 hh h0] with z hz
  simp [hz]

theorem v075329 (f : v129527) (hf : f ≠ 0) : ∃ (k : ℕ) (u : v129527), IsUnit u ∧ f = w055576 ^ k * u := by
  obtain ⟨_, g, hg, rfl⟩ := f
  cases w472461 : analyticOrderAt g 0 with
  | top =>
    exact absurd (Subtype.ext (Germ.coe_eq.mpr (analyticOrderAt_eq_top.mp w472461))) hf
  | coe n =>
    obtain ⟨h, hh, h0, hfac⟩ := hg.analyticOrderAt_eq_natCast.mp w472461
    refine ⟨n, mk h hh, w842674 hh h0, ?_⟩
    apply Subtype.ext
    show ((g : ℂ → ℂ) : w400965) = ((fun t : ℂ => t : ℂ → ℂ) : w400965) ^ n * (h : w400965)
    rw [← Germ.coe_pow, ← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [hfac] with z hz
    simp [hz]

theorem w283208 (u : v129527) (hu : IsUnit u) : ∃ g : v129527, (u : w400965) = Germ.map Complex.exp (g : w400965) := by
  obtain ⟨_, h, hh, rfl⟩ := u
  have h0 : h 0 ≠ 0 := (hu.map ev).ne_zero
  set c := Complex.log (h 0)
  have ha : AnalyticAt ℂ (fun t => c + Complex.log (h t / h 0)) 0 := by
    refine analyticAt_const.add ?_
    refine (analyticAt_clog ?_).comp (hh.div_const)
    simp [h0, Complex.one_mem_slitPlane]
  refine ⟨mk _ ha, ?_⟩
  show ((h : ℂ → ℂ) : w400965) = ((Complex.exp ∘ fun t => c + Complex.log (h t / h 0) : ℂ → ℂ) : w400965)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [w661931 hh h0] with z hz
  simp only [Function.comp, Complex.exp_add, c, Complex.exp_log h0,
    Complex.exp_log (div_ne_zero hz h0)]
  field_simp

instance w180191 : Nontrivial v129527 := ⟨⟨w055576, 0, w660975⟩⟩

instance w445073 : NoZeroDivisors v129527 := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨_, g, hg, rfl⟩ := a
  obtain ⟨_, k, hk, rfl⟩ := b
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · exact Or.inl (Subtype.ext (Germ.coe_eq.mpr h1))
  rcases hk.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
  · exact Or.inr (Subtype.ext (Germ.coe_eq.mpr h2))
  exfalso
  have h3 : ((g * k : ℂ → ℂ) : w400965) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : w400965) := congrArg Subtype.val hab
  have h4 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z * k z = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h3)
  obtain ⟨z, w922698, hz2, hz3⟩ := (h1.and (h2.and h4)).exists
  exact mul_ne_zero w922698 hz2 hz3

end w099071.P.w400059

namespace w099071.P

theorem w423271 : v132881 :=
  ⟨w400059.w423023, w400059.v075329, w400059.w283208,
    NoZeroDivisors.to_isDomain v129527⟩

end w099071.P
