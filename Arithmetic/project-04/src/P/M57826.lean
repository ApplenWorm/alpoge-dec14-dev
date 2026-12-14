import P.M67718

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w162871
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n}

private theorem w983874 (hU : U.w169128) {O : Set (v506607 n)} {σ : v506607 n → X}
    (h : U.w166675 O σ) {ξ : v506607 n} (hξ : ξ ∈ O) : ∀ᶠ x in 𝓝[U.Ω] (σ ξ), U.p x ∈ O ∧ σ (U.p x) = x := by
  refine Eventually.and ?_ (w412877 hU h hξ)
  exact (v151688 hU _ (h.2.2 ξ hξ).1).eventually (h.1.mem_nhds ((h.2.2 ξ hξ).2.symm ▸ hξ))

private theorem w776168 (hU : U.w169128) {O : Set (v506607 n)} {σ : v506607 n → X}
    (h : U.w166675 O σ) {ξ : v506607 n} (hξ : ξ ∈ O) {f : X → ℂ} (hx : σ ξ ∈ closure {x ∈ U.Ω | f x ≠ 0}) :
    ∃ ζ ∈ O, (f ∘ σ) ζ ≠ 0 := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  obtain ⟨y, hy, hy'⟩ := (((w983874 hU h hξ).filter_mono
    (nhdsWithin_mono _ (sep_subset _ fun x => f x ≠ 0))).and self_mem_nhdsWithin).exists
  exact ⟨U.p y, hy.1, by rw [Function.comp_apply, hy.2]; exact hy'.2⟩

theorem w042536 (w846178 : w698173) (hU : U.w169128) (hc : IsPreconnected U.Ω) {f : X → ℂ} (hf : U.w750543 f)
    (w713276 : ∃ x ∈ U.Ω, f x ≠ 0) : U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0} := by
  have := isPreconnected_iff_preconnectedSpace.1 hc
  obtain ⟨x₀, hx₀⟩ := w713276
  have hopen : IsOpen (Subtype.val ⁻¹' closure {x ∈ U.Ω | f x ≠ 0} : Set U.Ω) := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨r, hr, σ, -, hσ, -⟩ := w373724 hU (hU.2.1 x x.2)
    obtain ⟨hs, e⟩ := hσ ⟨x, x.2, rfl⟩
    have hm := mem_ball_self (x := U.p x) hr
    have hd := (w846178 n _ _ isOpen_ball (convex_ball _ _).isPreconnected (hf _ _ hs)
      (w776168 hU hs hm (by rw [e]; exact hx))).1
    have w000881 := w983874 hU hs hm
    rw [e, nhdsWithin_eq_map_subtype_coe x.2] at w000881
    filter_upwards [mem_map.1 w000881] with y hy
    have h := ((hs.2.1 _ hy.1).mono (sep_subset _ _)).mem_closure (hd hy.1)
      (t := {x ∈ U.Ω | f x ≠ 0}) fun ζ hζ => ⟨(hs.2.2 ζ hζ.1).1, hζ.2⟩
    rwa [hy.2] at h
  have h := IsClopen.eq_univ ⟨isClosed_closure.preimage continuous_subtype_val, hopen⟩
    ⟨⟨x₀, hx₀.1⟩, subset_closure hx₀⟩
  exact fun x hx => h.ge (mem_univ (⟨x, hx⟩ : U.Ω))

theorem w771083 (w846178 : w698173) (hU : U.w169128) {f : X → ℂ} (hf : U.w750543 f)
    (hd : U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0}) : volume (U.p '' {x ∈ U.Ω | f x = 0}) = 0 := by
  refine measure_null_of_locally_null _ ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, σ, -, hσ, hb⟩ := w373724 hU (hU.2.1 x hx.1)
  have := (hU.2.2.2 (U.p x)).to_subtype
  have hm := mem_ball_self (x := U.p x) hr
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds _ hr), measure_mono_null
    (t := ⋃ i, {ζ ∈ ball (U.p x) r | (f ∘ σ i) ζ = 0}) ?_ (measure_iUnion_null fun i => ?_)⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, hyb⟩
    obtain ⟨i, -, hi⟩ := (hb _ hyb).surjOn (show y ∈ U.v288850 (U.p y) from ⟨hy.1, rfl⟩)
    exact mem_iUnion.2 ⟨i, hyb, (congrArg f hi).trans hy.2⟩
  · exact (w846178 n _ _ isOpen_ball (convex_ball _ _).isPreconnected (hf _ _ (hσ i).1)
      (w776168 hU (hσ i).1 hm (hd ((hσ i).1.2.2 _ hm).1))).2.1

end w439130.w705092.v776857.w162871
