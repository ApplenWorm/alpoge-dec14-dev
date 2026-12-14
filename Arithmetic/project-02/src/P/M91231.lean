module
public import P.M82382
public import P.M28183
public import P.M49385
public import P.M71587

@[expose] public section

noncomputable section

namespace w439130.w250134

open scoped IntermediateField.algebraAdjoinAdjoin

open w563048.V w655421 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k] [Algebra K L]
  [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsAlgClosed k] [w523590 k L] [CharZero F]

variable (k L) in
theorem w573733 {x : K} (hx : Transcendental F x) :
    ∃ (y : K) (G : k[X][Y]), w309741 (algebraMap K L x) (algebraMap K L y) G := by
  have hsep := w798476 k L hx
  have : FiniteDimensional k⟮algebraMap K L x⟯ L := w275895 hsep.1
  have : FiniteDimensional F⟮x⟯ K :=
    Module.finite_of_finrank_pos (by rw [w692973 k L hx]; exact Module.finrank_pos)
  have : CharZero F⟮x⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective
  obtain ⟨y₀, hy₀⟩ := Field.exists_primitive_element F⟮x⟯ K
  have halg : IsAlgebraic (Algebra.adjoin F {x}) y₀ :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin F {x}) F⟮x⟯ K).2
      (Algebra.IsAlgebraic.isAlgebraic y₀)
  obtain ⟨c, hc, hint⟩ := halg.exists_integral_multiple
  have w982931 : (c : K) ≠ 0 := fun h => hc (Subtype.ext h)
  have hcx : (c : K) ∈ F⟮x⟯ := algebra_adjoin_le_adjoin F {x} c.2
  have hyc : c • y₀ = (c : K) * y₀ := rfl
  have w275887 : F⟮x⟯⟮c • y₀⟯ = ⊤ := by
    rw [eq_top_iff, ← hy₀, adjoin_simple_le_iff]
    have h2 : (c : K)⁻¹ * (c • y₀) ∈ F⟮x⟯⟮c • y₀⟯ :=
      mul_mem (inv_mem (IntermediateField.algebraMap_mem F⟮x⟯⟮c • y₀⟯ ⟨(c : K), hcx⟩))
        (mem_adjoin_simple_self _ _)
    convert h2 using 1
    rw [hyc, inv_mul_cancel_left₀ w982931]
  have w116649 : adjoin F {x, c • y₀} = ⊤ := by
    rw [← adjoin_simple_adjoin_simple, w275887, restrictScalars_top]
  have htop : adjoin k {algebraMap K L x, algebraMap K L (c • y₀)} = ⊤ := by
    simpa [Set.image_pair] using w607619 k L w116649
  have hmem : ∀ r : Algebra.adjoin F {x},
      algebraMap K L r ∈ Algebra.adjoin k {algebraMap K L x} := by
    rintro ⟨r, hr⟩
    induction hr using Algebra.adjoin_induction with
    | mem a ha =>
      show algebraMap K L a ∈ _
      rw [Set.mem_singleton_iff.1 ha]
      exact Algebra.subset_adjoin (Set.mem_singleton _)
    | algebraMap a =>
      show algebraMap K L (algebraMap F K a) ∈ _
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F k L]
      exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb => simpa using add_mem ha hb
    | mul a b _ _ ha hb => simpa using mul_mem ha hb
  have w642536 : IsIntegral (Algebra.adjoin k {algebraMap K L x}) (algebraMap K L (c • y₀)) :=
    IsIntegral.map_of_comp_eq
      (((algebraMap K L).comp (Algebra.adjoin F {x}).val.toRingHom).codRestrict
        (Algebra.adjoin k {algebraMap K L x}) hmem) (algebraMap K L) (by ext; rfl) hint
  have hreg := (v844292 hsep _).1 w642536
  have hm : (minpoly k⟮algebraMap K L x⟯ (algebraMap K L (c • y₀))).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral _)
  choose q hq using fun i : ℕ => w691509 hsep _ hreg i
  set m := minpoly k⟮algebraMap K L x⟯ (algebraMap K L (c • y₀)) with w206037
  set φ := (aeval (AdjoinSimple.gen k (algebraMap K L x)) :
    k[X] →ₐ[k] k⟮algebraMap K L x⟯).toRingHom with hφ
  set G : k[X][Y] := X ^ m.natDegree + ∑ i : Fin m.natDegree, C (q i) * X ^ (i : ℕ) with w540422
  have hG : G.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have w723505 : G.map φ = m := by
    conv_rhs => rw [hm.as_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun i => C (m.coeff i) * X ^ i)]
    simp [G, Polynomial.map_sum, hq, φ]
  have w578022 : k⟮algebraMap K L x⟯⟮algebraMap K L (c • y₀)⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := k), adjoin_simple_adjoin_simple, htop]
  refine ⟨c • y₀, G, hsep.1, hG, ?_, htop, ?_⟩
  · rw [← w010648, w723505, minpoly.aeval]
  · rw [← hG.natDegree_map φ, w723505, ← adjoin.finrank (Algebra.IsIntegral.isIntegral _), w578022,
      finrank_top']

end w439130.w250134
