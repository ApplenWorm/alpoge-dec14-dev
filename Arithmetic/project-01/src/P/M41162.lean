module

public import P.M85615

@[expose] public section

open Finset Filter Topology TopologicalSpace
noncomputable section
namespace w357961.v174784.w136327

def w623087 (δ : ℝ) (K K' : Set v297605) : Prop := ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ

private theorem w605504 {K : Set v297605} (hK : IsClosed K)
    (h : ∀ δ > 0, ∃ K' : Set v297605, Convex ℝ K' ∧ w623087 δ K K' ∧ w623087 δ K' K) : Convex ℝ K := by
  intro p hp q hq a b ha hb hab
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K', hc, h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', w985840⟩ := h1 q hq
  obtain ⟨r, hr, w227885⟩ := h2 _ (hc hp' hq' ha hb hab)
  refine ⟨r, hr, (dist_triangle _ (a • p' + b • q') _).trans_lt ?_⟩
  have h3 : dist (a • p + b • q) (a • p' + b • q') ≤ a * (ε / 3) + b * (ε / 3) := by
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    gcongr
  rw [← add_mul, hab] at h3
  linarith

theorem w017784 {ι : Type} (𝒰 : Ultrafilter ι) {L : Set v297605} (hL : IsCompact L) (w881715 : ι → Set v297605)
    (h : ∀ i, (w881715 i).Nonempty ∧ IsCompact (w881715 i) ∧ Convex ℝ (w881715 i) ∧ w881715 i ⊆ L) :
    ∃ K : Set v297605, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), w623087 δ K (w881715 i) ∧ w623087 δ (w881715 i) K := by
  let C : ι → NonemptyCompacts v297605 := fun i => ⟨⟨w881715 i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨K, hKL, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds (𝒰.map C)
    (by rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]; exact Eventually.of_forall fun i => (h i).2.2.2)
  have w752278 : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), w623087 δ K (w881715 i) ∧ w623087 δ (w881715 i) K := fun δ hδ => by
    filter_upwards [Metric.tendsto_nhds.1 (show Tendsto C 𝒰 (𝓝 K) from hlim) δ hδ] with i hi
    rw [NonemptyCompacts.dist_eq] at hi
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (C i).nonempty K.nonempty
      (C i).isCompact.isBounded K.isCompact.isBounded
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hp hi hfin
      exact ⟨q, hq, by rw [dist_comm]; exact hpq.le⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (s := (C i : Set v297605)) hp hi hfin
      exact ⟨q, hq, hpq.le⟩
  refine ⟨K, ⟨K.nonempty, K.isCompact, w605504 K.isCompact.isClosed fun δ hδ => ?_, hKL⟩, w752278⟩
  obtain ⟨i, hi⟩ := (w752278 δ hδ).exists
  exact ⟨w881715 i, (h i).2.2.1, hi⟩

def v092244 (c : v297605) (τ : ℝ) (p : v297605) : v297605 := (1 - τ) • p + τ • c

open Pointwise in
theorem w431328 {K : Set v297605} (hK : Bornology.IsBounded K) (w713276 : K.Nonempty) (c : v297605) {τ : ℝ} (hτ : τ ≤ 1) :
    w772680 (v092244 c τ '' K) = (1 - τ) * w772680 K := by
  have e : v092244 c τ '' K = (1 - τ) • K + {τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]
    rfl
  rw [e, w509988 (hK.smul₀ _) Bornology.isBounded_singleton w713276.smul_set (Set.singleton_nonempty _),
    w651073 hK (sub_nonneg.2 hτ), w809100, add_zero]

private theorem w727381 {K : Set v297605} (w713276 : K.Nonempty) : ∃ (S : Set v297605) (c : v297605) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, w477261, hind⟩ := exists_affineIndependent ℝ v297605 K
  have hfin : S.Finite := (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance
  have hS : S.Nonempty := by
    rw [← affineSpan_nonempty ℝ, w477261, affineSpan_nonempty]
    exact w713276
  obtain ⟨_, c, hc, -⟩ := (hS.mono (subset_convexHull ℝ S)).intrinsicInterior (convex_convexHull ℝ S)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  have hK : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, w477261]
    exact subset_affineSpan ℝ K
  refine ⟨S, c, r, hfin, hSK, interior_subset (s := Subtype.val ⁻¹' _) hc, hr, fun p hp q hq t ht => ?_⟩
  refine @hball ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hK hp) (hK hq) c.2⟩ ?_
  simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]

theorem w214105 {K : Set v297605} (w713276 : K.Nonempty) (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset v297605, S.Nonempty ∧ (S : Set v297605) ⊆ K ∧
      v092244 c τ '' K ⊆ convexHull ℝ (S : Set v297605) := by
  obtain ⟨S₀, c, r, w398238, w209012, hc₀, hr, hball⟩ := w727381 w713276
  refine ⟨c, convexHull_min w209012 hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, w076243, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  have w325299 : ∀ p ∈ K, ∃ q ∈ N, dist p q < τ * r := fun p hp => by simpa using hcover hp
  refine ⟨(w398238.union hfin).toFinset, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, -⟩ := w325299 _ w713276.choose_spec
    exact ⟨q, by simp [hq]⟩
  · simpa using ⟨w209012, w076243⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpq⟩ := w325299 p hp
    rw [Set.Finite.coe_toFinset]
    have w740289 : ‖((1 - τ) / τ) • (p - q)‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hτ1) hτ.le), ← dist_eq_norm,
        div_mul_eq_mul_div, div_lt_iff₀ hτ]
      nlinarith [dist_nonneg (x := p) (y := q)]
    have hmem := convex_convexHull ℝ (S₀ ∪ N) (subset_convexHull ℝ _ (Or.inr hq))
      (convexHull_mono Set.subset_union_left (hball p hp q (w076243 hq) _ w740289)) (sub_nonneg.2 hτ1) hτ.le
      (sub_add_cancel 1 τ)
    convert hmem using 1
    rw [v092244, smul_add, smul_smul, mul_div_cancel₀ _ hτ.ne']
    module

end w357961.v174784.w136327
