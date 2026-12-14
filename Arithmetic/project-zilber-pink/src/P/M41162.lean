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
  obtain ⟨K', hK', h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', w985840⟩ := h1 q hq
  obtain ⟨z, hz, w775185⟩ := h2 _ (hK' hp' hq' ha hb hab)
  have hd := dist_add_add_le (a • p) (b • q) (a • p') (b • q')
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hd
  have hT := dist_triangle (a • p + b • q) (a • p' + b • q') z
  obtain rfl : b = 1 - a := by linarith
  exact ⟨z, hz, by nlinarith [mul_le_mul_of_nonneg_left hpp ha, mul_le_mul_of_nonneg_left w985840 hb]⟩

theorem w017784 {ι : Type} (𝒰 : Ultrafilter ι) {L : Set v297605} (hL : IsCompact L)
    (w881715 : ι → Set v297605)
    (h : ∀ i, (w881715 i).Nonempty ∧ IsCompact (w881715 i) ∧ Convex ℝ (w881715 i) ∧ w881715 i ⊆ L) :
    ∃ K : Set v297605, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), w623087 δ K (w881715 i) ∧ w623087 δ (w881715 i) K := by
  let f : ι → NonemptyCompacts v297605 := fun i => ⟨⟨w881715 i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨C, w686387, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds
    (𝒰.map f) (le_principal_iff.2 (mem_map.2 (univ_mem' fun i => (h i).2.2.2)))
  have key : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), w623087 δ C (w881715 i) ∧ w623087 δ (w881715 i) C := by
    intro δ hδ
    filter_upwards [hlim (Metric.ball_mem_nhds C hδ)] with i hi
    have hd : Metric.hausdorffDist (w881715 i) C < δ := hi
    have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (h i).1 C.nonempty
      (h i).2.1.isBounded C.isCompact.isBounded
    exact ⟨fun p hp => (Metric.exists_dist_lt_of_hausdorffDist_lt' hp hd fin).imp
      fun q h => ⟨h.1, (dist_comm p q).trans_le h.2.le⟩,
      fun p hp => (Metric.exists_dist_lt_of_hausdorffDist_lt hp hd fin).imp
        fun q h => ⟨h.1, h.2.le⟩⟩
  exact ⟨C, ⟨C.nonempty, C.isCompact, w605504 C.isCompact.isClosed fun δ hδ =>
    let ⟨i, hi⟩ := (key δ hδ).exists; ⟨w881715 i, (h i).2.2.1, hi⟩, w686387⟩, key⟩

def v092244 (c : v297605) (τ : ℝ) (p : v297605) : v297605 := (1 - τ) • p + τ • c

open Pointwise in
theorem w431328 {K : Set v297605} (hK : Bornology.IsBounded K) (w713276 : K.Nonempty) (c : v297605)
    {τ : ℝ} (hτ : τ ≤ 1) :
    w772680 (v092244 c τ '' K) = (1 - τ) * w772680 K := by
  have w102701 : v092244 c τ '' K = (1 - τ) • K + {τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]; rfl
  rw [w102701, w509988 (hK.smul₀ _) Bornology.isBounded_singleton w713276.smul_set
    (Set.singleton_nonempty _), w651073 hK (by linarith), w809100, add_zero]

private theorem w727381 {K : Set v297605} (w713276 : K.Nonempty) : ∃ (S : Set v297605) (c : v297605) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, w477261, hind⟩ := exists_affineIndependent ℝ v297605 K
  have w901280 : S.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => by
    obtain ⟨p, hp⟩ := w713276
    simpa [← w477261, h] using subset_affineSpan ℝ K hp
  obtain ⟨c, hc⟩ := (intrinsicInterior_nonempty (convex_convexHull ℝ S)).2 w901280.convexHull
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  have hKA : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, w477261]; exact subset_affineSpan ℝ K
  refine ⟨S, y, r, (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance, hSK,
    by have := interior_subset hy; exact this, hr, fun p hp q hq t ht => ?_⟩
  exact hball (a := ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hKA hp) (hKA hq) y.2⟩)
    (by simpa [Subtype.dist_eq, dist_eq_norm] using ht)

theorem w214105 {K : Set v297605} (w713276 : K.Nonempty) (hK : IsCompact K)
    (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset v297605, S.Nonempty ∧ (S : Set v297605) ⊆ K ∧
      v092244 c τ '' K ⊆ convexHull ℝ (S : Set v297605) := by
  obtain ⟨S₀, c, r, w209012, w619137, hc₀, hr, hS⟩ := w727381 w713276
  refine ⟨c, convexHull_min w619137 hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, w076243, hN, hcov⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  refine ⟨hN.toFinset ∪ w209012.toFinset, by simpa using Or.inr (convexHull_nonempty_iff.1 ⟨c, hc₀⟩),
    by simpa using Set.union_subset w076243 w619137, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
  rw [Metric.mem_ball] at hpq
  have ht : 0 ≤ (1 - τ) / τ := div_nonneg (by linarith) hτ.le
  have w965594 : τ * ((1 - τ) / τ) = 1 - τ := by field_simp
  have hw := hS p hp q (w076243 hq) ((1 - τ) / τ) (by
    rw [norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm]
    nlinarith [mul_le_mul_of_nonneg_left hpq.le ht, mul_pos hτ hr,
      (by field_simp : (1 - τ) / τ * (τ * r) = (1 - τ) * r)])
  have heq : v092244 c τ p = (1 - τ) • q + τ • (((1 - τ) / τ) • (p - q) + c) := by
    rw [v092244, smul_add, smul_smul, w965594, smul_sub]; abel
  rw [heq]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp [hq]))
    (convexHull_mono (by simp) hw) (by linarith) hτ.le
    (by ring)

end w357961.v174784.w136327
