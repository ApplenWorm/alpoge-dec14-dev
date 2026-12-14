module
public import P.M96732
public import P.M13264

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

private theorem w036084 {α : Type*} {g : α → ℝ} (hg : g.HasFiniteMulSupport)
    (hpos : ∀ a, 0 < g a) : log (∏ᶠ a, g a) = ∑ᶠ a, log (g a) := by
  have hs : Function.mulSupport g ⊆ (hg.toFinset : Set α) := by
    simp [Function.mulSupport]
  rw [finprod_eq_prod_of_mulSupport_subset g hs,
    finsum_eq_sum_of_support_subset (fun a ↦ log (g a)) (s := hg.toFinset) ?_]
  · exact log_prod fun a _ ↦ (hpos a).ne'
  · intro a ha
    apply hs
    intro h1
    exact ha (by simp [h1])

private theorem w910590 {α : Type*} {g : α → ℝ} (hg : g.HasFiniteMulSupport)
    (hpos : ∀ a, 0 < g a) : 0 < ∏ᶠ a, g a := by
  have hs : Function.mulSupport g ⊆ (hg.toFinset : Set α) := by
    simp [Function.mulSupport]
  rw [finprod_eq_prod_of_mulSupport_subset g hs]
  exact Finset.prod_pos fun a _ ↦ hpos a

theorem w461980 {L : Type} [Field L] [NumberField L] {ρ : L} (hρ : ρ ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 L), (w698702 v ρ : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
      ∑ σ : L →+* ℂ, log ‖σ ρ‖ := by
  have hinf : ∀ v : InfinitePlace L, 0 < v ρ := fun v ↦ v.pos_iff.mpr hρ
  have hfin : ∀ w : FinitePlace L, 0 < w ρ := fun w ↦ (w.pos_iff).mpr hρ
  have h := congrArg log (prod_abs_eq_one hρ)
  rw [log_one, log_mul (Finset.prod_pos fun v _ ↦ pow_pos (hinf v) _).ne'
    (w910590 (FinitePlace.hasFiniteMulSupport hρ) hfin).ne',
    log_prod fun v _ ↦ (pow_pos (hinf v) _).ne',
    w036084 (FinitePlace.hasFiniteMulSupport hρ) hfin, w633272] at h
  simp_rw [log_pow] at h
  rw [w601395 log ρ]
  have hf : ∑ᶠ v : HeightOneSpectrum (𝓞 L), log (FinitePlace.mk v ρ) =
      -∑ᶠ v : HeightOneSpectrum (𝓞 L), (w698702 v ρ : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_neg_distrib]
    exact finsum_congr fun v ↦ by rw [w725948 hρ v, neg_mul]
  rw [hf] at h
  linarith

end w387988
