module

public import P.M51632
public import P.M82622
public import P.M29016
public import P.M47825

@[expose] public section

namespace w920300.w930170

open NumberField

private theorem w906470 (a : 𝓞 ℚ) :
    Ideal.absNorm (Ideal.span {a}) = (Rat.ringOfIntegersEquiv a).natAbs := by
  rw [Ideal.absNorm_span_singleton]
  congr 1
  have ha : ((Rat.ringOfIntegersEquiv a : ℤ) : 𝓞 ℚ) = a := by
    have h := map_intCast Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv a)
    rw [Int.cast_id, RingEquiv.symm_apply_apply] at h
    exact h.symm
  calc Algebra.norm ℤ a
      = Algebra.norm ℤ (algebraMap ℤ (𝓞 ℚ) (Rat.ringOfIntegersEquiv a)) := by simp [ha]
    _ = Rat.ringOfIntegersEquiv a ^ Module.finrank ℤ (𝓞 ℚ) := Algebra.norm_algebraMap _
    _ = Rat.ringOfIntegersEquiv a := by
        rw [NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]

private theorem w975588 {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  haveI : IsPrincipalIdealRing (𝓞 ℚ) := classNumber_eq_one_iff.mp Rat.classNumber_eq
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun I J => Subtype.ext ?_⟩, ⟨⟨Ideal.span {(n : 𝓞 ℚ)}, ?_⟩⟩⟩
  · obtain ⟨I, hI⟩ := I
    obtain ⟨J, w513829⟩ := J
    simp only
    rw [← Submodule.IsPrincipal.span_singleton_generator I,
      ← Submodule.IsPrincipal.span_singleton_generator J] at *
    rw [w906470] at hI w513829
    rcases Int.natAbs_eq_natAbs_iff.mp (hI.trans w513829.symm) with h | h
    · rw [Rat.ringOfIntegersEquiv.injective h]
    · have h' : Submodule.IsPrincipal.generator I = -Submodule.IsPrincipal.generator J :=
        Rat.ringOfIntegersEquiv.injective (by rw [h, map_neg])
      rw [h']
      exact Ideal.span_singleton_neg _
  · rw [w906470, map_natCast, Int.natAbs_natCast]

private theorem w799385 {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, dedekindZeta]
  refine LSeries_congr (fun {n} hn => ?_) s
  simp only [w975588 hn, Nat.cast_one, Pi.one_apply]

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem w566170 (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (w826622 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ w684373 (1 : (⊤ : Subgroup Gal(M/ℚ)) →* ℂˣ) *
      Complex.exp (w258296 (w780900 (⊤ : Subgroup Gal(M/ℚ)) 1) s)) :
    F (1 / 2) ≠ 0 := by
  have hG : ∀ s : ℂ, 1 < s.re → F s = (s - 1) * riemannZeta s := by
    intro s hs
    have h1 : w684373 (1 : (⊤ : Subgroup Gal(M/ℚ)) →* ℂˣ) = 1 := by simp [w684373]
    have h2 : w780900 (⊤ : Subgroup Gal(M/ℚ)) 1 = fun _ => (1 : ℂ) := funext w076900
    rw [w826622 s hs, h1, pow_one, h2, w920300.v335278.w298242 (K := ℚ) (L := M) hs,
      w799385 hs]
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by simp) 1).isPreconnected
  have hFa : AnalyticOnNhd ℂ F ({1}ᶜ : Set ℂ) :=
    hF.differentiableOn.analyticOnNhd isOpen_compl_singleton
  have w292498 : AnalyticOnNhd ℂ (fun s => (s - 1) * riemannZeta s) ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd (fun s hs => ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hs))).differentiableWithinAt)
      isOpen_compl_singleton
  have h2U : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff]
    norm_num
  have w000881 : F =ᶠ[nhds (2 : ℂ)] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    exact hG s hs
  have heq := hFa.eqOn_of_preconnected_of_eventuallyEq w292498 hU h2U w000881
  have w117673 : (1 / 2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff]
    norm_num
  rw [heq w117673]
  have hz : riemannZeta ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
    w883580.w867986 (by norm_num) (by norm_num)
  refine mul_ne_zero (by norm_num) ?_
  simpa using hz

end w920300.w930170
