import P.M79214
import P.M03102

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w162871
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n}

theorem v151688 (hU : U.w169128) : ContinuousOn U.p U.Ω := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  exact fun x => hU.2.2.1.continuousAt (hU.2.1 x x.2)

private theorem v139665 (hU : U.w169128) {x : X} (hx : x ∈ U.Ω) :
    ∃ τ : v506607 n → X, ∀ᶠ y in 𝓝[U.Ω] x, τ (U.p y) = y := by
  obtain ⟨O, τ, hO, hτ, e⟩ := w242501 hU.2.2.1 (hU.2.1 x hx)
  have h := hτ.w557197 ⟨⟨x, hx⟩, rfl⟩ hO
  rw [e] at h
  refine ⟨fun ζ => τ ⟨⟨x, hx⟩, rfl⟩ ζ, ?_⟩
  rw [nhdsWithin_eq_map_subtype_coe hx, eventually_map]
  exact h.mono fun y hy => congrArg Subtype.val hy.2

theorem w412877 (hU : U.w169128) {O : Set (v506607 n)} {σ : v506607 n → X} (h : U.w166675 O σ)
    {ξ : v506607 n} (hξ : ξ ∈ O) : ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x := by
  obtain ⟨hx, hp⟩ := h.2.2 ξ hξ
  obtain ⟨τ, hτ⟩ := v139665 hU hx
  have h1 : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
    simpa only [ContinuousWithinAt, hp] using v151688 hU _ hx
  have h2 := (w195662 h hξ).comp h1
  filter_upwards [hτ, h2.eventually hτ, h1.eventually (h.1.mem_nhds hξ)] with x e e' hO
  rw [Function.comp_apply, (h.2.2 _ hO).2] at e'
  exact e'.symm.trans e

theorem w373724 (hU : U.w169128) {ξ : v506607 n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ r > (0 : ℝ), ∃ σ : U.v288850 ξ → v506607 n → X, (∀ ζ ∈ ball ξ r, MvPolynomial.eval ζ U.Δ ≠ 0) ∧
      (∀ i, U.w166675 (ball ξ r) (σ i) ∧ σ i ξ = i) ∧
        ∀ ζ ∈ ball ξ r, BijOn (fun i => σ i ζ) univ (U.v288850 ζ) := by
  obtain ⟨O, τ, w509855, hτ, e⟩ := w242501 hU.2.2.1 hξ
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hτ.isOpen.inter (w637747 U.Δ)) ξ ⟨w509855, hξ⟩
  let j : U.v288850 ξ → U.Ω.domRestrict U.p ⁻¹' {ξ} := fun x => ⟨⟨x, x.2.1⟩, x.2.2⟩
  have hs : ∀ i, U.w166675 (ball ξ r) fun ζ => τ (j i) ζ := fun i =>
    ⟨isOpen_ball, continuous_subtype_val.comp_continuousOn ((hτ.continuousOn _).mono fun _ hζ => (hb hζ).1),
      fun ζ hζ => ⟨(τ (j i) ζ).2, hτ.v055241 _ (hb hζ).1⟩⟩
  refine ⟨r, hr, fun i ζ => τ (j i) ζ, fun ζ hζ => (hb hζ).2, fun i => ⟨hs i, congrArg Subtype.val (e (j i))⟩,
    fun ζ hζ => ⟨fun i _ => (hs i).2.2 ζ hζ, fun i _ i' _ hi => ?_, fun x hx => ?_⟩⟩
  · have := (hτ.bijOn ζ (hb hζ).1).injOn (mem_univ (j i)) (mem_univ (j i')) (Subtype.ext hi)
    exact Subtype.ext (congrArg (fun y => y.1.1) this)
  · obtain ⟨i, -, hi⟩ := (hτ.bijOn ζ (hb hζ).1).surjOn (show (⟨x, hx.1⟩ : U.Ω) ∈ _ from hx.2)
    exact ⟨⟨i.1.1, i.1.2, i.2⟩, mem_univ _, congrArg Subtype.val hi⟩

theorem w292701 (hU : U.w169128) (f : X → ℂ) : U.w750543 f ↔ ∀ x ∈ U.Ω, ∃ O σ, U.w166675 O σ ∧ U.p x ∈ O ∧
    σ (U.p x) = x ∧ DifferentiableOn ℂ (f ∘ σ) O := by
  constructor
  · intro hf x hx
    obtain ⟨r, hr, σ, -, hσ, -⟩ := w373724 hU (hU.2.1 x hx)
    obtain ⟨hs, e⟩ := hσ ⟨x, hx, rfl⟩
    exact ⟨_, _, hs, mem_ball_self hr, e, hf _ _ hs⟩
  · intro H O σ h ξ hξ
    obtain ⟨hx, hp⟩ := h.2.2 ξ hξ
    obtain ⟨O', σ', h', w494166, e, hd⟩ := H _ hx
    rw [hp] at w494166 e
    have h1 := w412877 hU h' w494166
    rw [e] at h1
    refine ((hd.differentiableAt (h'.1.mem_nhds w494166)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(w195662 h hξ).eventually h1, h.1.mem_nhds hξ] with ζ hζ hO
    rw [(h.2.2 ζ hO).2] at hζ
    simp only [Function.comp_apply, hζ]

theorem w950735 (hU : U.w169128) {f : X → ℂ} (hf : U.w750543 f) : ContinuousOn f U.Ω := by
  intro x hx
  obtain ⟨O, σ, h, hO, e, hd⟩ := (w292701 hU f).1 hf x hx
  have h1 := w412877 hU h hO
  rw [e] at h1
  have h2 := (hd.continuousOn.continuousAt (h.1.mem_nhds hO)).comp_continuousWithinAt (v151688 hU x hx)
  refine h2.congr_of_eventuallyEq (h1.mono fun y hy => ?_) ?_
  · simp only [Function.comp_apply, hy]
  · simp only [Function.comp_apply, e]

end w439130.w705092.v776857.w162871
