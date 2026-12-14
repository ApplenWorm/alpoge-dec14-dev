module
public import P.M92193
public import P.M49434

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}

private theorem w733639 {a : K} (ha : a ∈ Algebra.adjoin F {η.T}) : a ∈ F⟮η.T⟯ :=
  algebra_adjoin_le_adjoin F {η.T} ha

private theorem v024771.trace {u : K} (hu : η.v024771 u) :
    η.v024771 (Algebra.trace F⟮η.T⟯ K u : K) :=
  w083284 (η := η) (Algebra.adjoin F {η.T}).toSubring (fun _ ha => w733639 ha) hu

private theorem w317202 (Q : F[X]) : aeval η.T Q = (aeval (AdjoinSimple.gen F η.T) Q : K) :=
  (AdjoinSimple.coe_aeval_gen_apply F η.T Q).symm

theorem v024771.w412264 {u : K} (hu : η.v024771 u) :
    Algebra.trace F⟮η.T⟯ K u = aeval (AdjoinSimple.gen F η.T) (η.w021049 u) := by
  
  exact (w208318 hu.trace).symm

theorem w790298 {u : K} {Q : F[X]}
    (h : Algebra.trace F⟮η.T⟯ K u = aeval (AdjoinSimple.gen F η.T) Q) : η.w021049 u = Q := by
  
  rw [w021049, h, w995179]

theorem v702672.w336522 {D : ℕ} {u : K} (hu : η.v702672 D u) :
    (η.w021049 u).natDegree ≤ D := by
  
  refine w873982 (η := η) ⟨?_, ?_⟩
  · rw [w317202, ← hu.1.w412264]; exact hu.1.trace
  rw [w317202, ← hu.1.w412264]
  have hT : ((AdjoinSimple.gen F η.T ^ D)⁻¹ : F⟮η.T⟯) • u = u / η.T ^ D := by
    rw [Algebra.smul_def, map_inv₀, map_pow, AdjoinSimple.algebraMap_gen, div_eq_inv_mul]
  have hA : ∀ a ∈ (Algebra.adjoin F {η.T⁻¹}).toSubring, a ∈ F⟮η.T⟯ := fun _ ha =>
    Algebra.adjoin_le (S := F⟮η.T⟯.toSubalgebra)
      (Set.singleton_subset_iff.2 (F⟮η.T⟯.inv_mem (mem_adjoin_simple_self F η.T))) ha
  have h := w083284 _ hA (u := u / η.T ^ D) hu.2
  rw [← hT, map_smul, smul_eq_mul, IntermediateField.coe_mul] at h
  rwa [div_eq_inv_mul, ← AdjoinSimple.algebraMap_gen F η.T, ← map_pow, ← map_inv₀]

theorem w441184 {u w : K} (hu : η.v024771 u) (hw : η.v024771 w) :
    η.w021049 (u + w) = η.w021049 u + η.w021049 w := by
  
  apply w790298
  rw [map_add, hu.w412264, hw.w412264, map_add]

theorem w102434 {u : K} (hu : η.v024771 u) (Q : F[X]) :
    η.w021049 (aeval η.T Q * u) = Q * η.w021049 u := by
  
  apply w790298
  rw [w317202, ← IntermediateField.algebraMap_apply, ← Algebra.smul_def, map_smul, hu.w412264, smul_eq_mul, map_mul]

theorem w071165 {u : K} (hu : η.v024771 u) (c : F) : η.w021049 (c • u) = c • η.w021049 u := by
  
  have h : c • u = aeval η.T (C c) * u := by rw [aeval_C, Algebra.smul_def]
  rw [h, w102434 hu, smul_eq_C_mul]

theorem w382517 {ι : Type*} (s : Finset ι) (c : ι → F) {u : ι → K} (hu : ∀ i ∈ s, η.v024771 (u i)) :
    η.w021049 (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • η.w021049 (u i) := by
  
  apply w790298
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.map_smul_of_tower, (hu i hi).w412264, map_smul]

theorem w901213 {m : ℕ} (c : Fin m → F) {u : Fin m → K} (hu : ∀ a, η.v024771 (u a)) {w : K}
    (hw : η.v024771 w) (j : ℕ) :
    η.w021049 (w * (∑ a, c a • u a) ^ j) =
      ∑ τ : Fin j → Fin m, (∏ i, c (τ i)) •
        η.w021049 (w * ∏ a, u a ^ (Finset.univ.filter fun i => τ i = a).card) := by
  
  classical
  have h : w * (∑ a, c a • u a) ^ j = ∑ τ : Fin j → Fin m, (∏ i, c (τ i)) •
      (w * ∏ a, u a ^ (Finset.univ.filter fun i => τ i = a).card) := by
    rw [Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp_rw [Finset.prod_smul, ← Finset.prod_const, Finset.prod_fiberwise' Finset.univ τ u]
    rw [mul_smul_comm]
  rw [h, w382517]
  intro τ _
  exact hw.mul (IsIntegral.prod _ fun a _ => (hu a).pow _)

end Frame

end w439130.w250134
