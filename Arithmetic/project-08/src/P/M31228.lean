module

public import P.M78254

public section

namespace w387988

open Filter Topology

private lemma w926674 {a b : WithTop ℤ} (hb : b ≠ ⊤) (hab : b ≤ a) : 0 ≤ a - b := by
  lift b to ℤ using hb
  induction a with
  | top => simp
  | coe a =>
    norm_cast at hab ⊢
    omega

theorem w049444 : w601331 := by
  intro L f g hf hg w524057 w977443 hgt hle
  set q : ℂ → ℂ := f / g with w603913
  have hq : MeromorphicOn q Set.univ := fun z _ ↦ (hf z).div (hg z)
  set h := toMeromorphicNFOn q Set.univ
  have w348626 (z : ℂ) : h =ᶠ[𝓝[≠] z] q := hq.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)
  have hdiff : Differentiable ℂ h := fun z ↦ by
    refine ((meromorphicNFOn_toMeromorphicNFOn q Set.univ (Set.mem_univ z)
      ).meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_).differentiableAt
    rw [meromorphicOrderAt_toMeromorphicNFOn hq (Set.mem_univ z),
      meromorphicOrderAt_div (hf z) (hg z)]
    exact w926674 (hgt z) (hle z)
  have hper (z w : ℂ) (hw : w ∈ L.lattice) : h (z + w) = h z := by
    have hcont : Tendsto (· + w) (𝓝[≠] z) (𝓝 (z + w)) :=
      ((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds
    have hshift : Tendsto (· + w) (𝓝[≠] z) (𝓝[≠] (z + w)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
        (eventually_nhdsWithin_of_forall fun u hu ↦ by simpa using hu)
    have heq : (fun u ↦ h (u + w)) =ᶠ[𝓝[≠] z] h := by
      filter_upwards [hshift.eventually (w348626 (z + w)), w348626 z] with u hu hu'
      rw [hu, hu']
      simp [w603913, w524057 w hw, w977443 w hw]
    exact tendsto_nhds_unique
      ((hdiff.continuous.tendsto (z + w)).comp hcont |>.congr' heq)
      (hdiff.continuous.continuousAt.mono_left nhdsWithin_le_nhds)
  have hbdd := (IsZLattice.isCompact_range_of_periodic L.lattice h hdiff.continuous
    fun z w hw ↦ hper z w hw).isBounded
  refine ⟨h 0, fun z ↦ ?_⟩
  filter_upwards [w348626 z, (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hg z)).1 (hgt z)]
    with u hu hgu
  rw [hdiff.apply_eq_apply_of_bounded hbdd 0 u, hu, w603913, Pi.div_apply, div_mul_cancel₀ _ hgu]

end w387988
