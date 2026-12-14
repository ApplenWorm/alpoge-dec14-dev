module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup Filter Topology Set
open scoped MatrixGroups ModularForm ENNReal

private lemma w077189 : ProperlyDiscontinuousSMul SL(2, ℤ) ℍ := by
  refine ⟨fun {K L} hK hL => ?_⟩
  have h := (Subgroup.properlyDiscontinuousSMul_iff _).mp properlyDiscontinuousSL2ZRange hK hL
  refine (h.preimage Matrix.SpecialLinearGroup.mapGL_injective.injOn).subset ?_
  rintro γ ⟨_, ⟨x, hx, rfl⟩, hy⟩
  exact ⟨⟨γ, rfl⟩, _, ⟨x, hx, rfl⟩, hy⟩

private lemma w065810 : ContinuousConstSMul SL(2, ℤ) ℍ :=
  ⟨fun γ => by
    show Continuous fun x : ℍ => Matrix.SpecialLinearGroup.mapGL ℝ γ • x
    exact continuous_const_smul _⟩

private lemma w952820 {M : ℕ} {x y : ℍ} (h : ∀ γ ∈ Gamma0 M, γ • x ≠ y) :
    ∀ᶠ p : ℍ × ℍ in 𝓝 (x, y), ∀ γ ∈ Gamma0 M, γ • p.1 ≠ p.2 := by
  have := w077189
  have := w065810
  have : ContinuousConstSMul (Gamma0 M) ℍ := ⟨fun γ => continuous_const_smul (γ : SL(2, ℤ))⟩
  let : Setoid ℍ := MulAction.orbitRel (Gamma0 M) ℍ
  let q : ℍ → Quotient (MulAction.orbitRel (Gamma0 M) ℍ) := Quotient.mk'
  have hq : Continuous q := continuous_quotient_mk'
  have hxy : q x ≠ q y := by
    intro e
    obtain ⟨γ, hγ⟩ := Quotient.exact e
    refine h _ (γ⁻¹).2 ?_
    rw [← hγ]
    exact inv_smul_smul γ y
  obtain ⟨u, v, hu, w573381, huv⟩ := t2_separation_nhds hxy
  filter_upwards [prod_mem_nhds (hq.continuousAt hu) (hq.continuousAt w573381)] with p hp γ hγ e
  have h1 : q p.2 = q p.1 := Quotient.sound ⟨⟨γ, hγ⟩, e⟩
  exact Set.disjoint_left.mp huv hp.1 (h1 ▸ hp.2)

private lemma w670032 (hE : w179665) {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} {c : ℕ} (hM : 1 ≤ M) (hc : 1 ≤ c) (ha : a 1 ≠ 0) (hf : w669086 f a) (τ : ℍ) :
    𝓝 ((c : ℂ) * w924160 a τ) ≤ map (fun σ : ℍ => (c : ℂ) * w924160 a σ) (𝓝 τ) := by
  obtain ⟨-, hd, -, -⟩ := hE M f a hM hf
  let g : ℂ → ℂ := fun z => (c : ℂ) * w924160 a (ofComplex z)
  have w197245 : ∀ σ : ℍ, HasDerivAt g ((c : ℂ) * (2 * π * Complex.I * f σ)) σ := by
    intro σ
    simpa [g, SlashAction.slash_one] using (hd 1 σ).const_mul (c : ℂ)
  have hU : IsOpen upperHalfPlaneSet := isOpen_upperHalfPlaneSet
  have han : AnalyticOnNhd ℂ g upperHalfPlaneSet :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (w197245 ⟨z, hz⟩).differentiableAt.differentiableWithinAt) hU
  have w428092 : map (fun σ : ℍ => (c : ℂ) * w924160 a σ) (𝓝 τ) = map g (𝓝 (τ : ℂ)) := by
    rw [← isOpenEmbedding_coe.map_nhds_eq, Filter.map_map]
    congr 1
    funext σ
    simp [g, ofComplex_apply]
  have w741465 : g τ = (c : ℂ) * w924160 a τ := by simp [g, ofComplex_apply]
  rw [w428092, ← w741465]
  rcases (han τ τ.2).eventually_constant_or_nhds_le_map_nhds with hconst | hle
  · exfalso
    have hpre : IsPreconnected upperHalfPlaneSet := (convex_halfSpace_im_gt 0).isPreconnected
    have heq := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hpre τ.2 hconst
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    have w029106 : (f : ℍ → ℂ) = 0 := by
      funext σ
      have h2 : HasDerivAt g 0 σ := (hasDerivAt_const (σ : ℂ) (g τ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU.mem_nhds σ.2) heq)
      have := (w197245 σ).unique h2
      simpa [hc0, Real.pi_ne_zero, Complex.I_ne_zero] using this
    have h1 := hf 1
    rw [w029106, qExpansion_zero] at h1
    simp at h1
    exact ha (by exact_mod_cast h1.symm)
  · exact hle

theorem w149259 : w961219 := by
  intro hE M f a c L k hM hc ha hf
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨τ, w781119, hτ⟩
  have hS : ∀ᶠ σ : Fin k → ℍ in 𝓝 τ, ∀ i j, ∀ γ ∈ Gamma0 M, γ • σ i = σ j → i = j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ _ _ => hij
    · have w713276 : ∀ γ ∈ Gamma0 M, γ • τ i ≠ τ j := fun γ hγ e => hij (hτ i j γ hγ e)
      have ht : Tendsto (fun σ : Fin k → ℍ => (σ i, σ j)) (𝓝 τ) (𝓝 (τ i, τ j)) :=
        ((continuous_apply i).prodMk (continuous_apply j)).tendsto τ
      filter_upwards [ht.eventually (w952820 w713276)] with σ hσ γ hγ e
      exact absurd e (hσ γ hγ)
  have hS' : {σ : Fin k → ℍ | ∀ i j, ∀ γ ∈ Gamma0 M, γ • σ i = σ j → i = j} ∈
      Filter.pi fun i => 𝓝 (τ i) := by
    rw [← nhds_pi]
    exact hS
  obtain ⟨I, -, V, hV, w361248⟩ := Filter.mem_pi.mp hS'
  let φ : ℍ → ℂ := fun σ => (c : ℂ) * w924160 a σ
  have hloc : ∀ i, ∀ᶠ w' in 𝓝 w, w' + (φ (τ i) - w) ∈ φ '' V i := by
    intro i
    have hmem : φ '' V i ∈ 𝓝 (φ (τ i)) :=
      w670032 hE hM hc ha hf (τ i) (image_mem_map (hV i))
    have ht : Tendsto (fun w' : ℂ => w' + (φ (τ i) - w)) (𝓝 w) (𝓝 (φ (τ i))) := by
      have : Tendsto (fun w' : ℂ => w' + (φ (τ i) - w)) (𝓝 w) (𝓝 (w + (φ (τ i) - w))) :=
        tendsto_id.add_const _
      rwa [add_sub_cancel] at this
    exact ht hmem
  filter_upwards [eventually_all.2 hloc] with w' hw'
  choose σ w194465 hσ using hw'
  refine ⟨σ, fun i => ?_, w361248 fun i _ => w194465 i⟩
  have he : (c : ℂ) * w924160 a (σ i) - w' = (c : ℂ) * w924160 a (τ i) - w := by
    have := hσ i
    simp only [φ] at this
    rw [this]
    ring
  rw [he]
  exact w781119 i

end w387988
