import Mathlib
import P.M33870
import P.M62015
import P.M58045
import P.M71685
import P.M67685
import P.M28464
import P.M90985
import P.M59294

namespace v648205
namespace w636409

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem w259225 (hFE : w230043) (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (F : (Gal(L/K) →* ℂˣ) → ℂ → ℂ)
    (w203289 : F 1 = fun s =>
      v481545.w700534 hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2))
    (hF : ∀ ψ, ψ ≠ 1 → Differentiable ℂ (F ψ) ∧
      ∀ s : ℂ, 1 < s.re → F ψ s = (w043416 hr ψ).v368909 s * (w043416 hr ψ).w040367 s)
    (s : ℂ) : ∏ ψ ∈ w203552 K L, F ψ s = v481545.w700534 hFE L s := by
  classical
  have hK0 : |(discr K : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero K)
  have w262360 : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero L)
  have w462571 : ∀ z : ℂ, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (z / 2) *
      (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (z / 2) =
      ((|(discr L : ℝ)| : ℝ) : ℂ) ^ (z / 2) := by
    intro z
    rw [← Complex.mul_cpow_ofReal_nonneg (abs_nonneg _)
      (div_nonneg (abs_nonneg _) (abs_nonneg _)), ← Complex.ofReal_mul, mul_div_cancel₀ _ hK0]
  have key : ∀ z : ℂ, 1 < z.re → ∏ ψ ∈ w203552 K L, F ψ z = v481545.w700534 hFE L z := by
    intro z hz
    have h1 : (1 : Gal(L/K) →* ℂˣ) ∈ w203552 K L := by simp [w203552]
    have w220781 : ∏ ψ ∈ (w203552 K L).erase 1, F ψ z = ∏ ψ ∈ (w203552 K L).erase 1,
        (w043416 hr ψ).v368909 z * (w043416 hr ψ).w040367 z :=
      Finset.prod_congr rfl (fun ψ hψ => (hF ψ (Finset.ne_of_mem_erase hψ)).2 z hz)
    have w313712 : F 1 z = z * (z - 1) * ((|(discr L : ℝ)| : ℝ) : ℂ) ^ (z / 2) *
        ((w043416 (K := K) (L := L) hr 1).v368909 z *
          (w043416 (K := K) (L := L) hr 1).w040367 z) := by
      rw [w203289]
      simp only
      rw [v481545.w173907 hFE K hz, w237881 hr hz, w043154.v368909,
        w008953 hr, ← w462571 z]
      simp only [Finset.card_empty, Nat.sub_zero, pow_zero, mul_one]
      ring
    rw [← Finset.mul_prod_erase _ _ h1, w220781, w313712, mul_assoc,
      Finset.mul_prod_erase _ (fun ψ => (w043416 hr ψ).v368909 z * (w043416 hr ψ).w040367 z) h1,
      Finset.prod_mul_distrib, w309355 hr hab z, ← w249794 hr hab hz,
      v481545.w173907 hFE L hz]
    ring
  have hdiff : ∀ ψ, Differentiable ℂ (F ψ) := by
    intro ψ
    by_cases h : ψ = 1
    · subst h
      rw [w203289]
      refine (v481545.w467062 hFE K).mul (fun z => ?_)
      refine DifferentiableAt.const_cpow (differentiableAt_id.div_const 2) (Or.inl ?_)
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero w262360 hK0)
    · exact (hF ψ h).1
  have w546845 : Differentiable ℂ (fun z => ∏ ψ ∈ w203552 K L, F ψ z) :=
    Differentiable.fun_finsetProd (fun ψ _ => hdiff ψ)
  have w528665 := v481545.w467062 hFE L
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
  have heq : (fun z => ∏ ψ ∈ w203552 K L, F ψ z) =ᶠ[nhds (2 : ℂ)] v481545.w700534 hFE L :=
    Filter.eventually_of_mem (hopen.mem_nhds h2) (fun z hz => key z hz)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (fun z _ => w546845.analyticAt z) (fun z _ => w528665.analyticAt z) isPreconnected_univ
    (Set.mem_univ 2) heq (Set.mem_univ s)

end

end w636409
end v648205
