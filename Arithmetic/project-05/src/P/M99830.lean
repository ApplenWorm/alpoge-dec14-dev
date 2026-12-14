module
public import P.M03587
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Geometry.Euclidean.Basic

@[expose] public section

noncomputable section

namespace w387988.w206840

open w533159 Filter

private def w522475 (b : ℕ) : Finset ℝ :=
  (Finset.range (b + 1) ×ˢ Finset.range (b + 1)).image fun nd ↦ (nd.1 : ℝ) / nd.2

private theorem w455042 {b : ℕ} {t : ℚ} (ht : w684569 b t) (h₀ : 0 ≤ t) :
    (t : ℝ) ∈ w522475 b := by
  refine Finset.mem_image.mpr ⟨(t.num.natAbs, t.den), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht.1), Finset.mem_range.mpr (Nat.lt_succ_of_le ht.2)⟩,
    ?_⟩
  have hnum : ((t.num.natAbs : ℤ) : ℝ) = t.num := by
    rw [Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h₀)]
  simpa [Rat.cast_def] using congrArg (· / (t.den : ℝ)) hnum

private theorem w509933 {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hc : c₁ ≠ c₂) (r₁ r₂ : ℝ) :
    {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂}.encard ≤ 2 := by
  by_cases h : ∃ x ∈ {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂},
      ∃ y ∈ {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂}, x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    refine (Set.encard_le_encard fun z hz ↦ ?_).trans (Set.encard_pair hxy).le
    exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
      hc hxy hx.1 hy.1 hz.1 hx.2 hy.2 hz.2
  · push Not at h
    exact (Set.encard_le_one_iff.mpr fun x y hx hy ↦ h x hx y hy).trans one_le_two

private theorem w889326 {T : Set (EuclideanSpace ℝ (Fin 2))}
    {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hc : c₁ ≠ c₂) {b : ℕ}
    (hT : ∀ z ∈ T, w024773 b z c₁ ∧ w024773 b z c₂) : T.Finite := by
  set D := w522475 b
  have hsub : T ⊆ ⋃ r ∈ D ×ˢ D, {z | dist z c₁ = r.1 ∧ dist z c₂ = r.2} := by
    intro z hz
    obtain ⟨⟨t₁, ht₁, h₁⟩, ⟨t₂, ht₂, h₂⟩⟩ := hT z hz
    have hmem : ((t₁ : ℝ), (t₂ : ℝ)) ∈ D ×ˢ D := Finset.mem_product.mpr
      ⟨w455042 ht₁ (Rat.cast_nonneg.mp (h₁ ▸ dist_nonneg)),
        w455042 ht₂ (Rat.cast_nonneg.mp (h₂ ▸ dist_nonneg))⟩
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h₁, h₂⟩
  have w725415 : T.encard ≤ (((D ×ˢ D).card * 2 : ℕ) : ℕ∞) := by
    refine (Set.encard_le_encard hsub).trans ((Finset.set_encard_biUnion_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 2 fun r _ ↦ w509933 hc _ _).trans ?_
    simp
  exact Set.finite_of_encard_le_coe w725415

private theorem w063398 {ι : Type} [Finite ι] {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : w377823 S) {v : ι → EuclideanSpace ℝ (Fin 2)} (w573381 : ∀ i, v i ∈ S) :
    ∃ g, ∀ i j, w024773 g (v i) (v j) := by
  have h : ∀ᶠ g in atTop, ∀ i j, w024773 g (v i) (v j) := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    obtain ⟨t, ht⟩ := hS _ (w573381 i) _ (w573381 j)
    exact eventually_atTop.2 ⟨max t.num.natAbs t.den, fun g hg ↦
      ⟨t, ⟨(le_max_left _ _).trans hg, (le_max_right _ _).trans hg⟩, ht⟩⟩
  exact h.exists

private theorem w848809 {n : ℕ} (hn : 2 ≤ n) {B : ℕ → ℕ}
    {S Γ : Set (EuclideanSpace ℝ (Fin 2))} (hS : w377823 S)
    (hB : ∀ g, w506169 n g (B g) S Γ) (hinf : (S ∩ Γ).Infinite) : (S \ Γ).encard ≤ 4 := by
  by_contra! h
  obtain ⟨W, w328628, hW⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt h)
  have w716797 : W.Finite := Set.finite_of_encard_eq_coe hW
  have hcard : w716797.toFinset.card = 5 := by
    exact_mod_cast w716797.encard_eq_coe_toFinset_card.symm.trans hW
  let e := w716797.toFinset.equivFinOfCardEq hcard
  let w : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun j ↦ e.symm j
  have hw : Function.Injective w := Subtype.val_injective.comp e.symm.injective
  have w945463 (j : Fin 5) : w j ∈ S \ Γ := w328628 (w716797.mem_toFinset.1 (e.symm j).2)
  let f := hinf.natEmbedding
  let u : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ f i
  have hu : Function.Injective u := Subtype.val_injective.comp (f.injective.comp Fin.val_injective)
  have w625383 (i : Fin n) : u i ∈ S ∩ Γ := (f i).2
  obtain ⟨g, hg⟩ := w063398 hS (v := Sum.elim u w) fun
    | .inl i => (w625383 i).1
    | .inr j => (w945463 j).1
  have hN := hB g u w ⟨hu, w625383, fun i j ↦ hg (.inl i) (.inl j)⟩ hw w945463
    (by rintro _ ⟨j, rfl⟩ i; exact hg (.inr j) (.inl i))
  have w254759 : u ⟨0, by omega⟩ ≠ u ⟨1, by omega⟩ := hu.ne (by simp [Fin.ext_iff])
  exact hinf (w889326 w254759 fun z hz ↦ ⟨hN z hz _, hN z hz _⟩)

theorem w933427 : w726862 := fun _ ↦
  ⟨fun hB S hS a b c hab ↦ w848809 le_rfl hS fun g ↦ hB g S hS a b c hab,
    fun hB S hS c r hr ↦ w848809 (by norm_num) hS fun g ↦ hB g S hS c r hr⟩

end w387988.w206840
