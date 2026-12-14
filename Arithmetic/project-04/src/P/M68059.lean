import P.M18942

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V W Z : w166840 X n} {f g J : X → ℂ}

def w891391 (W : w166840 X n) : Prop :=
  ∀ x ∈ W.Ω, ∃ O σ, W.w166675 O σ ∧ W.p x ∈ O ∧ ∀ᶠ y in 𝓝[W.Ω] x, σ (W.p y) = y

theorem w244877 (sh : w742713) (hU : U.w169128) : w891391 U := by
  intro x hx
  obtain ⟨r, hr, σ, hσ, e⟩ := w334082 sh hU hx
  have h := (sh n X U hU).2.2.2.1 _ σ hσ _ (mem_ball_self hr)
  exact ⟨_, σ, hσ, mem_ball_self hr, by rwa [e] at h⟩

theorem w255873 (sh : w742713) (hU : U.w169128) (hs : V.Ω ⊆ U.Ω) (ho : ∀ x ∈ V.Ω, V.Ω ∈ 𝓝[U.Ω] x) :
    w891391 (v036057 U V) := by
  intro x hx
  obtain ⟨r, hr, σ, hσ, e⟩ := w334082 sh hU (hs hx)
  have h := (sh n X U hU).2.2.2.1 _ σ hσ _ (mem_ball_self hr)
  have hm : σ ⁻¹' V.Ω ∈ 𝓝 (U.p x) := by
    rw [← mem_map, w827561 sh hU hσ (mem_ball_self hr), e]
    exact ho x hx
  rw [e] at h
  refine ⟨ball (U.p x) r ∩ interior (σ ⁻¹' V.Ω), σ, ⟨isOpen_ball.inter isOpen_interior,
    hσ.2.1.mono inter_subset_left, fun ξ hξ => ⟨mem_preimage.1 (interior_subset hξ.2), (hσ.2.2 ξ hξ.1).2⟩⟩,
    ⟨mem_ball_self hr, mem_interior_iff_mem_nhds.2 hm⟩, h.filter_mono (nhdsWithin_mono _ hs)⟩

theorem w618872 (hW : w891391 W) (w976298 : Z.Ω = W.Ω) (hp : ∀ j, Z.w750543 fun x => W.p x j)
    (hf : W.w750543 f) : Z.w750543 f := by
  intro O τ hτ ξ hξ
  have hO := hτ.1.mem_nhds hξ
  obtain ⟨O', σ, hσ, hx, h⟩ := hW (τ ξ) (w976298 ▸ (hτ.2.2 ξ hξ).1)
  have ht : Tendsto τ (𝓝 ξ) (𝓝[W.Ω] (τ ξ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ.2.1.continuousAt hO, mem_of_superset hO fun ζ hζ => w976298 ▸ (hτ.2.2 ζ hζ).1⟩
  have hq : DifferentiableAt ℂ (fun ζ => W.p (τ ζ)) ξ :=
    differentiableAt_pi.2 fun j => (hp j O τ hτ).differentiableAt hO
  have hc := ((hf O' σ hσ).differentiableAt (hσ.1.mem_nhds hx)).comp ξ hq
  refine (hc.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ht.eventually h] with ζ hζ
  simp only [Function.comp_apply, hζ]

theorem w822934 (hs : V.Ω ⊆ U.Ω) (hf : U.w750543 f) : (v036057 U V).w750543 f := fun O σ hσ =>
  hf O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hs (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩

theorem w676910 {X' : Type} [TopologicalSpace X'] {π : X' → X} (hπ : ContinuousOn π (π ⁻¹' W.Ω)) (hf : W.w750543 f) :
    (W.pull π).w750543 (f ∘ π) := fun O σ hσ =>
  hf O (π ∘ σ) ⟨hσ.1, hπ.comp hσ.2.1 fun ξ hξ => (hσ.2.2 ξ hξ).1, hσ.2.2⟩

theorem w779605 (sh : w742713) (hU : U.w169128) (hf : U.w750543 f) {x : X} (hx : x ∈ U.Ω)
    (h : f x ≠ 0) : {y ∈ U.Ω | f y ≠ 0} ∈ 𝓝[U.Ω] x := by
  exact inter_mem self_mem_nhdsWithin
    ((((sh n X U hU).2.2.2.2.2.1 f hf) x hx).eventually (isOpen_ne.mem_nhds h))

theorem w221499 (sh : w742713) (hU : U.w712291) (hf : U.w750543 f) (hg : U.w750543 g)
    (hf₀ : ∃ x ∈ U.Ω, f x ≠ 0) (hg₀ : ∃ x ∈ U.Ω, g x ≠ 0) : ∃ x ∈ U.Ω, f x ≠ 0 ∧ g x ≠ 0 := by
  obtain ⟨x, hx, h⟩ := hg₀
  have hc := ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected f hf hf₀).1 hx
  obtain ⟨S, hS, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (w779605 sh hU.1 hg hx h)
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hc S hS
  exact ⟨y, hy'.1, hy'.2, (hsub ⟨hy, hy'.1⟩).2⟩

theorem w212932 (sh : w742713) (hU : U.w712291) {ι : Type} [Finite ι] {F : ι → X → ℂ}
    (hF : ∀ i, U.w750543 (F i)) (h₀ : ∀ i, ∃ x ∈ U.Ω, F i x ≠ 0) : ∃ x ∈ U.Ω, ∀ i, F i x ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ x ∈ U.Ω, ∏ i ∈ s, F i x ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact hU.2.nonempty.imp fun x hx => ⟨hx, by simp⟩
    | insert i s hi ih =>
      obtain ⟨x, hx, h⟩ := w221499 sh hU (hF i) (w402828 fun j _ => hF j) (h₀ i) ih
      exact ⟨x, hx, by rw [Finset.prod_insert hi]; exact mul_ne_zero h.1 h.2⟩
  obtain ⟨x, hx, h⟩ := key Finset.univ
  exact ⟨x, hx, fun i => Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)⟩

theorem w376503 (h : U.w575226 V J) : V.Ω ⊆ U.Ω := by
  obtain ⟨g, -, e, -⟩ := h.2.2.1
  exact e ▸ sep_subset _ _

theorem w386471 (sh : w742713) (hU : U.w169128) (h : U.w575226 V J) {x : X} (hx : x ∈ V.Ω) :
    V.Ω ∈ 𝓝[U.Ω] x := by
  obtain ⟨g, hg, e, -⟩ := h.2.2.1
  rw [e] at hx ⊢
  exact w779605 sh hU hg.1 hx.1 hx.2

theorem w702805 (h : U.w575226 V J) (i : Fin n) : (v036057 U V).w750543 fun x => V.p x i := by
  have hs := w376503 h
  obtain ⟨g, hg, e, hi⟩ := h.2.2.1
  obtain ⟨f, hf, hfg⟩ := hi i
  have w713276 : ∀ x ∈ V.Ω, g x ≠ 0 := fun x hx => (e.subset hx).2
  refine w811651 (w772980 (w822934 hs hf.1) (w433509 (w822934 hs hg.1) w713276)) fun x hx => ?_
  exact (mul_inv_eq_iff_eq_mul₀ (w713276 x hx)).2 (hfg x hx).symm

theorem w001616 (sh : w742713) (hU : U.w712291) (h : U.w575226 V J) :
    U.Ω ⊆ closure V.Ω := by
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, e, -⟩ := h.2.2.1
  rw [e] at hx ⊢
  exact ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x, hx⟩).1

theorem w550263 (sh : w742713) (hU : U.w712291) (h : U.w575226 V J) :
    volume (U.p '' (U.Ω \ V.Ω)) = 0 := by
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, e, -⟩ := h.2.2.1
  rw [e] at hx ⊢
  refine measure_mono_null (image_mono fun y hy => ?_)
    ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x, hx⟩).2
  exact ⟨hy.1, by_contra fun w713276 => hy.2 ⟨hy.1, w713276⟩⟩

end w439130.w705092.v776857
