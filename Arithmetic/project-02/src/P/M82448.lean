module
public import P.M93501
public import P.M67563

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace Frame

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] {η : Frame F K}

private instance w204867 (x : K) : CharZero F⟮x⟯ :=
  charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective

omit [CharZero F] in
private theorem v024771.pow {u : K} (hu : η.v024771 u) (k : ℕ) : η.v024771 (u ^ k) :=
  IsIntegral.pow hu k

omit [CharZero F] in
private theorem w096741 (Q : F[X]) : aeval η.T Q = (aeval (AdjoinSimple.gen F η.T) Q : K) :=
  aeval_algHom_apply F⟮η.T⟯.val (AdjoinSimple.gen F η.T) Q

omit [CharZero F] in
private theorem w475689 : Function.Injective (aeval (R := F) (AdjoinSimple.gen F η.T)) := by
  refine Function.Injective.of_comp (f := F⟮η.T⟯.val) ?_
  convert transcendental_iff_injective.1 η.transcendental using 1
  funext Q
  exact (w096741 Q).symm

omit [CharZero F] in
private theorem w962217 : η.v324270 0 = 0 := by
  simpa using w995179 (η := η) (0 : F[X])

omit [CharZero F] in
private theorem w933867 : η.v324270 1 = 1 := by
  simpa using w995179 (η := η) (1 : F[X])

private theorem w966691 (u : K) (j : ℕ) :
    (η.v167555 u).coeff j = η.v324270 ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j) := by
  rw [v167555, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by rw [LinearMap.charpoly_natDegree]; exact h), w962217]

private theorem w276256 (u : K) : (Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff η.v838020 = 1 := by
  have h := (LinearMap.charpoly_monic (Algebra.lmul F⟮η.T⟯ K u)).coeff_natDegree
  rwa [LinearMap.charpoly_natDegree] at h

theorem w554197 (A : Subring K) (hA : ∀ a ∈ A, a ∈ F⟮η.T⟯) {u : K}
    (hu : IsIntegral A u) (j : ℕ) : IsIntegral A ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) := by
  let : Algebra A F⟮η.T⟯ := (A.subtype.codRestrict F⟮η.T⟯ fun a ↦ hA a a.2).toAlgebra
  have : IsScalarTower A F⟮η.T⟯ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (w872922 hu j).map (IsScalarTower.toAlgHom A F⟮η.T⟯ K)

private theorem v024771.w460925 {u : K} (hu : η.v024771 u) (j : ℕ) :
    η.v024771 ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) :=
  w554197 (Algebra.adjoin F {η.T}).toSubring
    (fun _ ha ↦ algebra_adjoin_le_adjoin F {η.T} ha) hu j

theorem v024771.w895572 {u : K} (hu : η.v024771 u) :
    (η.v167555 u).map (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom =
      (Algebra.lmul F⟮η.T⟯ K u).charpoly := by
  ext j : 1
  rw [coeff_map, w966691]
  exact w208318 (hu.w460925 j)

theorem w943751 (u : K) : (η.v167555 u).natDegree = η.v838020 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ ?_) ?_
  · rw [w966691, coeff_eq_zero_of_natDegree_lt (by rw [LinearMap.charpoly_natDegree]; exact hN), w962217]
  · rw [w966691, w276256, w933867]
    exact one_ne_zero

theorem w802296 (u : K) : (η.v167555 u).Monic := by
  rw [Monic, leadingCoeff, w943751, w966691, w276256, w933867]

theorem v024771.w140837 {u : K} (hu : η.v024771 u) : aevalAeval η.T u (η.v167555 u) = 0 := by
  have key : aevalAeval η.T u = ((aeval u).restrictScalars F).comp (mapAlgHom (aeval (R := F) η.T)) :=
    algHom_ext' (by ext; simp) (by simp)
  have w428092 : (η.v167555 u).map (aeval (R := F) η.T).toRingHom =
      ((η.v167555 u).map (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom).map (algebraMap F⟮η.T⟯ K) := by
    rw [Polynomial.map_map]
    congr 1
    exact Polynomial.ringHom_ext (fun a ↦ by simp) (by simp)
  rw [key]
  change aeval u ((η.v167555 u).map (aeval (R := F) η.T).toRingHom) = 0
  rw [w428092, aeval_map_algebraMap,
    hu.w895572, Algebra.aeval_self_charpoly_lmul]

theorem v702672.w470994 {D : ℕ} {u : K} (hu : η.v702672 D u) (j : ℕ) :
    ((η.v167555 u).coeff j).natDegree ≤ (η.v838020 - j) * D := by
  obtain ⟨hr, hi⟩ := hu
  set c : F⟮η.T⟯ := (AdjoinSimple.gen F η.T ^ D)⁻¹ with w215133
  have hc : c • u = u / η.T ^ D := by
    rw [Algebra.smul_def, div_eq_mul_inv, mul_comm]
    simp [c]
  have hsub : ∀ a ∈ (Algebra.adjoin F {η.T⁻¹}).toSubring, a ∈ F⟮η.T⟯ := fun _ ha ↦
    Algebra.adjoin_le (S := F⟮η.T⟯.toSubalgebra)
      (Set.singleton_subset_iff.2 (show η.T⁻¹ ∈ F⟮η.T⟯ from inv_mem (mem_adjoin_simple_self F η.T))) ha
  have hi' : IsIntegral (Algebra.adjoin F {η.T⁻¹})
      ((c ^ (η.v838020 - j) * (Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : F⟮η.T⟯) : K) := by
    have h := w554197 _ hsub (u := c • u) (by rw [hc]; exact hi) j
    rwa [w947542] at h
  rw [w966691]
  apply w873982 (η := η)
  rw [w096741, w208318 (hr.w460925 j)]
  refine ⟨hr.w460925 j, ?_⟩
  convert hi' using 2
  simp only [c, IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_inv,
    AdjoinSimple.coe_gen]
  rw [div_eq_mul_inv, mul_comm, pow_mul', ← inv_pow]

theorem v024771.w983022 {u : K} (hu : η.v024771 u) {j : ℕ} (hj : j ≤ η.v838020) :
    ∑ i ∈ Finset.range j, (η.v167555 u).coeff (η.v838020 - i) * η.w021049 (u ^ (j - i)) =
      -(j : F[X]) * (η.v167555 u).coeff (η.v838020 - j) := by
  apply w475689 (η := η)
  unfold v838020 at hj ⊢
  rw [map_sum, map_mul, map_neg, map_natCast, w966691, w208318 (hu.w460925 _),
    ← w859005 (k := F⟮η.T⟯) (K := K) u hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, w966691, w208318 (hu.w460925 _), ← (hu.pow _).w412264]

theorem v024771.v812545 {u : K} (hu : η.v024771 u) :
    Algebra.norm F⟮η.T⟯ u =
      (-1) ^ η.v838020 * aeval (AdjoinSimple.gen F η.T) ((η.v167555 u).coeff 0) := by
  rw [w966691, w208318 (hu.w460925 0), Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff]
  rfl

theorem v024771.w346519 {u : K} (hu : η.v024771 u) (c : F) (j : ℕ) :
    (η.v167555 (c • u)).coeff j = c ^ (η.v838020 - j) • (η.v167555 u).coeff j := by
  have hcu : η.v024771 (c • u) := IsIntegral.smul c hu
  apply w475689 (η := η)
  rw [w966691, w966691, w208318 (hcu.w460925 j), ← algebraMap_smul F⟮η.T⟯ c u,
    w947542, map_smul (aeval (R := F) (AdjoinSimple.gen F η.T)), w208318 (hu.w460925 j),
    Algebra.smul_def, map_pow]
  rfl

theorem v024771.w782575 {u : K} (hu : η.v024771 u)
    (h : ∀ j, j < η.v838020 → η.w021049 (u ^ (j + 1)) = 0) : u = 0 := by
  refine w824102 (k := F⟮η.T⟯) (K := K) fun j hj ↦ ?_
  rw [(hu.pow _).w412264, h j hj, map_zero]

end Frame

end w439130.w250134
