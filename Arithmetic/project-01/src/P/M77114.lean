module

public import P.M84136

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.v174784.w229177
variable {C R : Type} [Preorder C] [Preorder R] (r : w141786 C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem w959453 (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' → ι) (f : κ' → κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) ≤ r.N b a m := by
  classical
  have h : m.submatrix f e = w996693 ℚ f * (m * (w996693 ℚ e).transpose) := by
    ext k i
    simp [w996693, Matrix.mul_apply]
  rw [h]
  refine (r.row b _ _ _ _ fun k' k hk => ?_).trans (r.col _ _ _ _ _ fun i i' hi => ?_)
  · have : k = f k' := by simpa [w996693] using hk
    exact this ▸ le_rfl
  · have : i = e i' := by simpa [w996693] using hi
    exact this ▸ le_rfl

theorem v182645 (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m := by
  refine le_antisymm (w959453 r b a m e f) ?_
  simpa [Function.comp_assoc] using w959453 r (b ∘ f) (a ∘ e) (m.submatrix f e) e.symm f.symm

theorem v707039 (b : κ → R) (a : ι → C) (m m' : Matrix κ ι ℚ) : r.N b a (m + m') ≤ r.N b a m + r.N b a m' := by
  classical
  have h : m + m' = (Matrix.fromCols 1 1 : Matrix κ (κ ⊕ κ) ℚ) *
      (Matrix.fromBlocks m 0 0 m' * (Matrix.fromRows 1 1 : Matrix (ι ⊕ ι) ι ℚ)) := by
    simp [Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]
  rw [h, ← (r.block b b a a m m' 0).1]
  refine (r.row (Sum.elim b b) _ _ _ _ ?_).trans (r.col _ _ _ _ _ ?_)
  · rintro k (k' | k') h <;> simp_all [Matrix.one_apply]
  · rintro (k | k) k' h <;> simp_all [Matrix.one_apply]

theorem v812981 {J : Type} (s : Finset J) (b : κ → R) (a : ι → C) (m : J → Matrix κ ι ℚ) :
    r.N b a (∑ j ∈ s, m j) ≤ ∑ j ∈ s, r.N b a (m j) :=
  Finset.le_sum_of_subadditive (r.N b a) (r.zero b a).le (v707039 r b a) s m

theorem w382626 [DecidableEq ι] [DecidableEq κ] (b : κ → R) (a : ι → C) (k : κ) (i : ι) (x : ℚ) :
    (r.N b a (Matrix.single k i x) : ℝ) ≤ r.v122109 (b k) (a i) := by
  have h : Matrix.single k i x =
      Matrix.single k () x * ((1 : Matrix Unit Unit ℚ) * Matrix.single () i (1 : ℚ)) := by
    simp
  rw [h]
  refine NNReal.coe_le_coe.2 ((r.row (fun _ => b k) _ _ _ _ fun k' _ hk => ?_).trans
    (r.col _ (fun _ => a i) _ _ _ fun _ i' hi => ?_))
  · have : k = k' := by
      by_contra w713276
      exact hk (Matrix.single_apply_of_row_ne w713276 _ _ _)
    exact this ▸ le_rfl
  · have : i = i' := by
      by_contra w713276
      exact hi (Matrix.single_apply_of_col_ne _ _ w713276 _)
    exact this ▸ le_rfl

theorem w428314 (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.v122109 (b k) (a i) := by
  classical
  calc (r.N b a m : ℝ) = r.N b a (∑ k, ∑ i, Matrix.single k i (m k i)) := by
        rw [← Matrix.matrix_eq_sum_single]
    _ ≤ ((∑ k, ∑ i, r.N b a (Matrix.single k i (m k i)) : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 ((v812981 r _ b a _).trans (sum_le_sum fun k _ => v812981 r _ b a _))
    _ ≤ _ := by
        push_cast
        exact sum_le_sum fun k _ => sum_le_sum fun i _ => w382626 r b a k i _

section w973788
variable {S : Type} (𝒰 : Ultrafilter S) (r : S → w141786 C R)
  (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).v122109 b a ≤ B)
include h

theorem v787995 (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    ∃ x, Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 x) := by
  choose B hB using h
  have bound : ∀ᶠ σ in (𝒰 : Filter S), (r σ).N b a m ∈ Set.Icc 0 (∑ k, ∑ i, B (b k) (a i)).toNNReal := by
    have all : ∀ᶠ σ in (𝒰 : Filter S), ∀ k i, (r σ).v122109 (b k) (a i) ≤ B (b k) (a i) :=
      eventually_all.2 fun k => eventually_all.2 fun i => hB _ _
    refine all.mono fun σ hσ => ⟨zero_le, NNReal.coe_le_coe.1 ?_⟩
    exact ((w428314 (r σ) b a m).trans (sum_le_sum fun k _ => sum_le_sum fun i _ => hσ k i)).trans
      (Real.le_coe_toNNReal _)
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun σ => (r σ).N b a m) (le_principal_iff.2 bound)
  exact ⟨x, hx⟩

theorem w326539 : ∃ r' : w141786 C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
    (m : Matrix κ ι ℚ), Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) := by
  have ex : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      ∃ x, Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 x) := fun _ _ _ _ => v787995 𝒰 r h
  choose N lim using ex
  refine ⟨{ N := N _ _
            zero b a := tendsto_nhds_unique (lim _ _ b a 0) (by simpa only [w141786.zero] using tendsto_const_nhds)
            col b a a' t q hq := le_of_tendsto_of_tendsto' (lim ..) (lim ..) fun σ => (r σ).col b a a' t q hq
            row b b' a t p hp := le_of_tendsto_of_tendsto' (lim ..) (lim ..) fun σ => (r σ).row b b' a t p hp
            block b b' a a' t t' w := ⟨?_, ?_⟩ }, lim _ _⟩
  · exact tendsto_nhds_unique (lim ..)
      (((lim ..).add (lim ..)).congr fun σ => ((r σ).block b b' a a' t t' w).1.symm)
  · exact le_of_tendsto_of_tendsto' ((lim ..).add (lim ..)) (lim ..) fun σ => ((r σ).block b b' a a' t t' w).2
end w973788

end w357961.v174784.w229177
