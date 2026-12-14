import Mathlib
import P.M88794
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w468798

private theorem w568682 {g : ℕ} {U : Set (v460876 g ℚ)} {C : v460876 g ℚ}
    (hC : C ∈ Submodule.span ℚ U) : C.map (Rat.cast : ℚ → ℝ) ∈ w600514 U := by
  induction hC using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero =>
    convert (w600514 U).zero_mem
    ext i j
    simp
  | add x y _ _ hx hy =>
    convert (w600514 U).add_mem hx hy
    ext i j
    simp
  | smul q x _ hx =>
    convert (w600514 U).smul_mem (q : ℝ) hx
    ext i j
    simp

private theorem w563119 {g : ℕ} {U : Set (v460876 g ℚ)} {a : v460876 g ℝ} (ha : a ∈ w600514 U) :
    ∀ l : ℝ →ₗ[ℚ] ℚ, a.map l ∈ Submodule.span ℚ U := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    intro l
    have hl : (u.map (Rat.cast : ℚ → ℝ)).map l = l 1 • u := by
      ext i j
      have h1 : ((u i j : ℚ) : ℝ) = u i j • (1 : ℝ) := by rw [Rat.smul_def, mul_one]
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [h1, map_smul, smul_eq_mul, mul_comm]
    rw [hl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hu)
  | zero =>
    intro l
    convert (Submodule.span ℚ U).zero_mem
    ext i j
    simp
  | add x y _ _ hx hy =>
    intro l
    convert (Submodule.span ℚ U).add_mem (hx l) (hy l)
    ext i j
    simp
  | smul r x _ hx =>
    intro l
    convert hx (l.comp (LinearMap.mulLeft ℚ r)) using 1
    ext i j
    simp

theorem w663006 : w542447 := by
  intro g U a
  refine ⟨fun ha => w563119 ha, fun h => ?_⟩
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let S := Finset.univ.biUnion
    (fun p : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) => (b.repr (a p.1 p.2)).support)
  have hsum : a = ∑ k ∈ S, b k • (a.map (b.coord k)).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    have hsub : (b.repr (a i j)).support ⊆ S :=
      Finset.subset_biUnion_of_mem
        (fun p : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) => (b.repr (a p.1 p.2)).support)
        (Finset.mem_univ (i, j))
    calc a i j = (b.repr (a i j)).sum (fun k c => c • b k) := by
          rw [← Finsupp.linearCombination_apply, b.linearCombination_repr]
      _ = ∑ k ∈ S, b.repr (a i j) k • b k :=
          Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => zero_smul _ _)
      _ = _ := by
          simp [Matrix.sum_apply, Rat.smul_def, mul_comm]
  rw [hsum]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (w568682 (h _))

end w810138.w468798
