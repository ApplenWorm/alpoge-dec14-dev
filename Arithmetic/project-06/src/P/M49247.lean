module

public import P.M78254

@[expose] public section

namespace w387988

open Filter Topology
open scoped PeriodPair

variable {L : PeriodPair}

private noncomputable def w401873 (L : PeriodPair) (c u : ℂ) : ℂ :=
  w492619 L u (c - u) ^ 2 / 4 - ℘[L] u - ℘[L] (c - u)

private lemma w490699 (hD : w231072) {c u : ℂ} (hu : u ∉ L.lattice)
    (hcu : c - u ∉ L.lattice) (w713276 : ℘[L] u ≠ ℘[L] (c - u)) :
    HasDerivAt (w401873 L c) 0 u := by
  obtain ⟨hp₁, hq₁⟩ := hD L u hu
  obtain ⟨hp₂, hq₂⟩ := hD L (c - u) hcu
  have hsub : HasDerivAt (fun v ↦ c - v) (-1) u := by simpa using (hasDerivAt_id u).const_sub c
  have hx := sub_ne_zero.2 w713276
  have h := ((((hq₁.sub (hq₂.comp u hsub)).div (hp₁.sub (hp₂.comp u hsub)) hx).pow 2).div_const
    4).sub hp₁ |>.sub (hp₂.comp u hsub)
  convert h using 1
  · ext v
    simp [w401873, w492619]
  have r₁ := L.derivWeierstrassP_sq u hu
  have r₂ := L.derivWeierstrassP_sq (c - u) hcu
  simp only [Pi.sub_apply, Pi.div_apply, Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one]
  field_simp
  linear_combination 2 * (℘'[L] u - ℘'[L] (c - u)) * (r₁ - r₂)

private lemma w020799 (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  Set.to_countable _

private lemma w451367 (hF : w513139) (hD : w231072)
    {c : ℂ} (hc : c ∉ L.lattice) :
    IsOpen {u | u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)} ∧
      IsPreconnected {u | u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)} := by
  set U := {u | u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)}
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  constructor
  · refine isOpen_iff_mem_nhds.2 fun u ⟨hu, hcu, w713276⟩ ↦ ?_
    have hsub : ContinuousAt (fun v ↦ c - v) u := by fun_prop
    have hcont : ContinuousAt (fun v ↦ ℘[L] v - ℘[L] (c - v)) u :=
      (hD L u hu).1.continuousAt.sub ((hD L (c - u) hcu).1.continuousAt.comp hsub)
    filter_upwards [hopen.mem_nhds hu, hsub.preimage_mem_nhds (hopen.mem_nhds hcu),
      hcont.eventually_ne (sub_ne_zero.2 w713276)] with v w573381 w144612 hne'
    exact ⟨w573381, w144612, sub_ne_zero.1 hne'⟩
  · have w725415 : (Uᶜ).Countable := by
      refine (((w020799 L).union ((w020799 L).image (c - ·))).union
        ((w020799 L).image fun l ↦ (c + l) / 2)).mono fun u hu ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_not, U] at hu
      by_cases hu₁ : u ∈ L.lattice
      · exact Or.inl (Or.inl hu₁)
      by_cases hu₂ : c - u ∈ L.lattice
      · exact Or.inl (Or.inr ⟨c - u, hu₂, by ring⟩)
      rcases (hF L).2 u hu₁ (c - u) hu₂ (hu hu₁ hu₂) with h | h
      · exact Or.inr ⟨u - (c - u), h, by ring⟩
      · exact absurd (by simpa using h) hc
    simpa using (w725415.isPathConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])).isConnected.isPreconnected

private lemma w375757 (hD : w231072) (hP : w228062) {c : ℂ}
    (hc : c ∉ L.lattice) :
    (∀ᶠ u in 𝓝[≠] 0, u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)) ∧
      Tendsto (w401873 L c) (𝓝[≠] 0) (𝓝 (℘[L] c)) := by
  obtain ⟨hA, hB⟩ := hP L
  have hu : Tendsto (fun u : ℂ ↦ u) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hcu : Tendsto (fun u ↦ c - u) (𝓝[≠] 0) (𝓝 c) := by
    simpa using tendsto_const_nhds.sub hu
  have hx₂ := (hD L c hc).1.continuousAt.tendsto.comp hcu
  have hy₂ := (hD L c hc).2.continuousAt.tendsto.comp hcu
  have hden : Tendsto (fun u ↦ u ^ 2 * ℘[L] u - u ^ 2 * ℘[L] (c - u)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hA.sub ((hu.pow 2).mul hx₂)
  have hnum : Tendsto (fun u ↦ (u ^ 2 * ℘[L] u) ^ 2 * ℘[L] (c - u)
      + u ^ 2 * (u ^ 2 * ℘[L] u) * ℘[L] (c - u) ^ 2
      - L.g₂ / 4 * (u ^ 2 * (u ^ 2 * ℘[L] u) + u ^ 4 * ℘[L] (c - u)) - L.g₃ * u ^ 4 / 2
      - u * (u ^ 3 * ℘'[L] u) * ℘'[L] (c - u) / 2) (𝓝[≠] 0) (𝓝 (℘[L] c)) := by
    simpa using (((((hA.pow 2).mul hx₂).add (((hu.pow 2).mul hA).mul (hx₂.pow 2))).sub
      ((tendsto_const_nhds (x := L.g₂ / 4)).mul (((hu.pow 2).mul hA).add ((hu.pow 4).mul hx₂)))).sub
      (((tendsto_const_nhds (x := L.g₃)).mul (hu.pow 4)).div_const 2)).sub
      (((hu.mul hB).mul hy₂).div_const 2)
  have hU : ∀ᶠ u in 𝓝[≠] 0, u ∉ L.lattice ∧ c - u ∉ L.lattice ∧
      u ^ 2 * ℘[L] u - u ^ 2 * ℘[L] (c - u) ≠ 0 := by
    have h₀ : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∉ L.lattice := by
      filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
        self_mem_nhdsWithin] with u hu w407711
      exact fun h ↦ w407711 (by simpa [h] using hu)
    filter_upwards [h₀, hcu (L.isClosed_lattice.isOpen_compl.mem_nhds hc),
      hden.eventually_ne one_ne_zero] with u h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  refine ⟨hU.mono fun u ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun h ↦ h₃ (by rw [h]; ring)⟩, ?_⟩
  refine (show Tendsto _ _ (𝓝 (℘[L] c)) by simpa using hnum.div (hden.pow 2) (by simp)).congr' ?_
  filter_upwards [hU, self_mem_nhdsWithin] with u ⟨h₁, h₂, h₃⟩ (w407711 : u ≠ 0)
  have hx : ℘[L] u - ℘[L] (c - u) ≠ 0 := fun h ↦ h₃ (by rw [← mul_sub, h, mul_zero])
  have r₁ := L.derivWeierstrassP_sq u h₁
  have r₂ := L.derivWeierstrassP_sq (c - u) h₂
  simp only [w401873, w492619, Pi.div_apply]
  field_simp
  linear_combination -2 * (r₁ + r₂)

theorem w857125 : w296698 := by
  intro hF hD hP L z w hz hw w713276
  have hc : z + w ∉ L.lattice := fun h ↦ w713276 <| by
    rw [show w = -z + (z + w) by ring, show -z + (z + w) = -z + (⟨z + w, h⟩ : L.lattice) from rfl,
      PeriodPair.weierstrassP_add_coe, PeriodPair.weierstrassP_neg]
  obtain ⟨hopen, hconn⟩ := w451367 hF hD hc
  obtain ⟨w000881, hlim⟩ := w375757 hD hP hc
  have w453528 : z ∈ {u | u ∉ L.lattice ∧ z + w - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (z + w - u)} := by
    simpa using ⟨hz, hw, w713276⟩
  have hderiv (v : ℂ) (w573381 : v ∈ {u | u ∉ L.lattice ∧ z + w - u ∉ L.lattice ∧
      ℘[L] u ≠ ℘[L] (z + w - u)}) : HasDerivAt (w401873 L (z + w)) 0 v :=
    w490699 hD w573381.1 w573381.2.1 w573381.2.2
  have hconst : Tendsto (w401873 L (z + w)) (𝓝[≠] 0) (𝓝 (w401873 L (z + w) z)) :=
    tendsto_const_nhds.congr' <| w000881.mono fun u hu ↦ hopen.is_const_of_deriv_eq_zero hconn
      (fun v w573381 ↦ (hderiv v w573381).differentiableAt.differentiableWithinAt)
      (fun v w573381 ↦ (hderiv v w573381).deriv) w453528 hu
  simpa [w401873] using tendsto_nhds_unique hlim hconst

end w387988
