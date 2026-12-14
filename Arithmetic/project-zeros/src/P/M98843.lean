module

public import P.M51632
public import P.M18163
public import P.M56011
public import P.M62316
public import P.M78464
public import P.M18694
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

namespace w920300.w930170

open NumberField NumberField.InfinitePlace Complex IntermediateField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem w793512 {Ξ R : ℂ → ℂ} (w943557 : Differentiable ℂ Ξ)
    (hR : DifferentiableOn ℂ R {s : ℂ | 0 < s.re}) (h : ∀ s : ℂ, 1 < s.re → Ξ s = R s) :
    ∀ s : ℂ, 0 < s.re → Ξ s = R s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA := w943557.differentiableOn.analyticOnNhd hU
  have hB := hR.analyticOnNhd hU
  have hconv : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt (r := 0)).isPreconnected
  have h2 : (2:ℂ) ∈ {s : ℂ | 0 < s.re} := by
    show (0:ℝ) < (2:ℂ).re
    norm_num
  have hO : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have w000881 : Ξ =ᶠ[nhds (2:ℂ)] R := by
    filter_upwards [hO.mem_nhds (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs using h s hs
  intro s hs
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB hconv h2 w000881 hs

theorem w631572 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (e a b : ℕ) :
    DifferentiableOn ℂ (fun s => s ^ e * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s)
      {s : ℂ | 0 < s.re} := by
  have hG : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ Gammaℝ z := by
    intro z hz
    have h : DifferentiableAt ℂ (fun s => ((Gammaℝ s)⁻¹)⁻¹) z :=
      (differentiable_Gammaℝ_inv z).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
    simpa only [inv_inv] using h
  intro s hs
  have hs' : 0 < s.re := hs
  have h1 : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have w417284 : DifferentiableAt ℂ (fun z => Gammaℝ (z + 1)) s :=
    (hG _ h1).comp s (differentiableAt_id.add_const 1)
  refine DifferentiableAt.differentiableWithinAt ?_
  exact (((differentiableAt_id.pow e).mul ((hG s hs').pow a)).mul (w417284.pow b)).mul (hF s)

theorem w112399 (hH : w632576) (hR : w590000) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (w826622 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ w684373 ψ * Complex.exp (w258296 (w780900 H ψ) s))
    (φ : M →+* ℂ) (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) :
    ∃ a b : ℕ, (a : ℂ) = (w780900 H ψ 1 + w780900 H ψ τ) / 2 ∧
      (b : ℂ) = (w780900 H ψ 1 - w780900 H ψ τ) / 2 ∧
      ∃ Ξ : ℂ → ℂ, Differentiable ℂ Ξ ∧ ∀ s : ℂ, 0 < s.re →
        Ξ s = s ^ w684373 ψ * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s := by
  classical
  obtain ⟨c, w970366, hcR⟩ := hR (fixedField H) M (v335278.w334899.w792657 H ψ)
  have hind : w780900 H ψ =
      w780900 (w229611 (fixedField H) M) (w903081 (v335278.w334899.w792657 H ψ)) := by
    rw [v335278.w334899.w074921]
    rfl
  obtain ⟨ha, hb⟩ := v335278.w218630 (v335278.w334899.w792657 H ψ) c hcR φ τ hτ
  refine ⟨nrRealPlaces (fixedField H) - c.w340140.card + nrComplexPlaces (fixedField H),
    c.w340140.card + nrComplexPlaces (fixedField H), by rw [hind]; exact ha,
    by rw [hind]; exact hb, ?_⟩
  have w204204 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ w684373 ψ * c.w040367 s := by
    intro s hs
    rw [w826622 s hs, v335278.w334899.w074921,
      v335278.w677200 (K := fixedField H) (fun g => (v335278.w334899.w792657 H ψ g : ℂ)) hs,
      v335278.w683106 (v335278.w334899.w792657 H ψ) c w970366 hs]
  have hG : ∀ s : ℂ, c.v368909 s =
      Gammaℝ s ^ (nrRealPlaces (fixedField H) - c.w340140.card + nrComplexPlaces (fixedField H)) *
        Gammaℝ (s + 1) ^ (c.w340140.card + nrComplexPlaces (fixedField H)) := by
    intro s
    unfold w043154.v368909
    rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, pow_add, pow_add]
    ring
  obtain ⟨⟨ξ, w117084, w901032, w218222⟩, -⟩ := hH (fixedField H) c
  refine ⟨if ψ = 1 then ξ else dslope (dslope ξ 0) 1, ?_, ?_⟩
  · split_ifs
    · exact w117084
    · have h0 := (Complex.differentiableOn_dslope (f := ξ) (c := 0) (s := Set.univ)
        Filter.univ_mem).mpr w117084.differentiableOn
      have h1 := (Complex.differentiableOn_dslope (f := dslope ξ 0) (c := 1) (s := Set.univ)
        Filter.univ_mem).mpr h0
      exact differentiableOn_univ.mp h1
  · refine w793512 ?_ (w631572 F hF _ _ _) ?_
    · split_ifs
      · exact w117084
      · have h0 := (Complex.differentiableOn_dslope (f := ξ) (c := 0) (s := Set.univ)
          Filter.univ_mem).mpr w117084.differentiableOn
        have h1 := (Complex.differentiableOn_dslope (f := dslope ξ 0) (c := 1) (s := Set.univ)
          Filter.univ_mem).mpr h0
        exact differentiableOn_univ.mp h1
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h; rw [h, Complex.zero_re] at hs; linarith
    have hs1 : s ≠ 1 := by
      intro h; rw [h, Complex.one_re] at hs; linarith
    have w497691 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    by_cases hψ : ψ = 1
    · have he : w684373 ψ = 1 := by simp [w684373, hψ]
      rw [if_pos hψ, w901032 s hs, w204204 s hs, hG s, he]
      ring
    · have he : w684373 ψ = 0 := by simp [w684373, hψ]
      have hψ' : v335278.w334899.w792657 H ψ ≠ 1 := by
        intro h'
        apply hψ
        refine MonoidHom.ext fun x => ?_
        have := DFunLike.congr_fun h' ((v335278.w334899.w375720 H).symm x)
        simpa [v335278.w334899.w792657] using this
      have hP : ¬ c.v137734 := fun   hP => hψ' (w168083 _ c w970366 hP)
      obtain ⟨w512697, w248778⟩ := w218222 hP
      rw [if_neg hψ, dslope_of_ne _ hs1, slope_def_field, dslope_of_ne _ hs0, dslope_of_ne _ one_ne_zero,
        slope_def_field, slope_def_field, w512697, w248778, w901032 s hs, w204204 s hs, hG s, he]
      field_simp
      ring

end w920300.w930170
