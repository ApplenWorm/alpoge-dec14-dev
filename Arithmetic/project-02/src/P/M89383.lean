import P.M47792

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.v728938
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X]

theorem w275564 (sh : w742713) {n : ℕ} {U : w166840 X n} (hU : U.w169128) {K : Set (v506607 n)}
    (hK : IsCompact K) (hΔ : ∀ ξ ∈ K, MvPolynomial.eval ξ U.Δ ≠ 0) : IsCompact (U.Ω ∩ U.p ⁻¹' K) := by
  have key : ∀ ξ ∈ K, ∃ S ∈ 𝓝 ξ, IsCompact (U.Ω ∩ U.p ⁻¹' (S ∩ K)) := by
    intro ξ hξ
    obtain ⟨r, hr, σ, -, hσ, hb⟩ := w653116 sh hU (hΔ ξ hξ)
    have hs : closedBall ξ (r / 2) ∩ K ⊆ ball ξ r :=
      inter_subset_left.trans (closedBall_subset_ball (half_lt_self hr))
    refine ⟨closedBall ξ (r / 2), closedBall_mem_nhds ξ (half_pos hr), ?_⟩
    have e : U.Ω ∩ U.p ⁻¹' (closedBall ξ (r / 2) ∩ K) = ⋃ i, σ i '' (closedBall ξ (r / 2) ∩ K) := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => ?_)
      · obtain ⟨i, -, hi⟩ := (hb _ (hs hx.2)).surjOn (show x ∈ U.v288850 (U.p x) from ⟨hx.1, rfl⟩)
        exact mem_iUnion.2 ⟨i, _, hx.2, hi⟩
      · rintro _ ⟨ζ, hζ, rfl⟩
        have h := (hσ i).2.2 ζ (hs hζ)
        exact ⟨h.1, by rwa [mem_preimage, h.2]⟩
    rw [e]
    exact isCompact_iUnion fun i =>
      (hK.inter_left isClosed_closedBall).image_of_continuousOn ((hσ i).2.1.mono hs)
  choose! S hS hc using key
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover S hS
  have e : U.Ω ∩ U.p ⁻¹' K = ⋃ ξ ∈ t, U.Ω ∩ U.p ⁻¹' (S ξ ∩ K) := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun ξ _ x hx => ⟨hx.1, hx.2.2⟩)
    obtain ⟨ξ, hξ, h⟩ := mem_iUnion₂.1 (hcov hx.2)
    exact mem_iUnion₂.2 ⟨ξ, hξ, hx.1, h, hx.2⟩
  rw [e]
  exact t.isCompact_biUnion fun ξ hξ => hc ξ (ht ξ hξ)

theorem w089504 (sh : w742713) {C : w166840 X 1} (hC : C.w169128) {K : Set ℂ} (hK : IsCompact K)
    (hΔ : ∀ z ∈ K, MvPolynomial.eval (fun _ => z) C.Δ ≠ 0) {G : X → ℝ} (hG : ContinuousOn G C.Ω) :
    ∃ c, ∀ z ∈ K, ∀ x ∈ C.v288850 (fun _ => z), |G x| ≤ c := by
  have hK' : IsCompact ((fun (z : ℂ) (_ : Fin 1) => z) '' K) := hK.image (continuous_pi fun _ => continuous_id)
  obtain ⟨c, hc⟩ := (w275564 sh hC hK' (forall_mem_image.2 hΔ)).exists_bound_of_continuousOn
    (hG.mono inter_subset_left)
  exact ⟨c, fun z hz x hx => hc x ⟨hx.1, z, hz, hx.2.symm⟩⟩

theorem w627906 (sh : w742713) {C : w166840 X 1} (hC : C.w169128) {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} (h : C.w038698 β e σ r) {G : X → ℝ} (hG : ContinuousOn G C.Ω)
    (hb : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), G (σ i s) ≤ c) : ∃ c, ∀ x ∈ C.Ω, G x ≤ c := by
  choose c hc using hb
  have w000881 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (∀ i, w940834 (e i) ρ ⊆ {s | G (σ i s) ≤ c i}) ∧ ρ ∈ Ioc 0 r :=
    (eventually_all.2 fun i => w197668 (h.2.2.1 i).1 (hc i)).and (Ioc_mem_nhdsGT h.1)
  obtain ⟨ρ, hρ, w150613, hρr⟩ := w000881.exists
  obtain ⟨a, ha⟩ := w089504 sh hC (w361533 C.Δ ρ)
    (fun z hz => w640680 w150613 hz) hG
  obtain ⟨b, hb⟩ := Finite.exists_le c
  refine ⟨max a b, fun x hx => ?_⟩
  have hf : x ∈ C.v288850 fun _ => C.p x 0 := ⟨hx, (w640075 _).symm⟩
  by_cases hz : C.p x 0 ∈ w798172 C.Δ ρ
  · obtain ⟨w, hw, rfl⟩ := (w372419 h w150613 hρr hz).surjOn hf
    exact le_max_of_le_right ((hρ w.1 hw.1).trans (hb _))
  · exact le_max_of_le_left ((le_abs_self _).trans (ha _ hz x hf))

end w439130.w705092.v776857.v728938
