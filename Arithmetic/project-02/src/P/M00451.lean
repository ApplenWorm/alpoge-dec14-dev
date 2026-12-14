module
public import P.M84034
import P.M82382

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)} {W : ValuationSubring K} {y : K} {G : F[X][Y]}

private theorem w549286.w713358 (h : η.w549286 l W y G) {Q : F[X]} (hQ : w085742 l Q) :
    aeval η.T Q ∈ W :=
  h.w855179 (w708562 hQ)

private theorem w549286.w227113 (h : η.w549286 l W y G) (j : ℕ) : w085742 l (G.coeff j) := by
  have hP := h.w284285
  have hlt : (G - X ^ G.natDegree).natDegree < η.v838020 := by
    rw [Frame.v838020, ← hP.natDegree_eq]
    by_cases h0 : G - X ^ G.natDegree = 0
    · rw [h0, natDegree_zero]
      exact hP.v708298
    · rw [natDegree_lt_iff_degree_lt h0, ← degree_eq_natDegree hP.monic.ne_zero]
      exact degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hP.monic.ne_zero]) hP.monic.ne_zero
        (by rw [hP.monic.leadingCoeff, leadingCoeff_X_pow])
  have hW : aevalAeval η.T y (G - X ^ G.natDegree) ∈ W := by
    rw [map_sub, hP.aeval_eq_zero, map_pow, aevalAeval_Y, zero_sub]
    exact neg_mem (pow_mem h.w472990 _)
  have hc := h.w150617 _ hlt hW j
  by_cases hj : j = G.natDegree
  · intro i
    rw [hj, hP.monic.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · simpa [coeff_X_pow, hj] using hc

theorem w549286.w101532 (h : η.w549286 l W y G) {u : K} (hu : η.v024771 u)
    (ht : ∀ j, j < η.v838020 → w085742 l (η.w021049 (u * y ^ j))) : u ∈ η.v942309 l := by
  have hP := h.w284285
  have hy : η.v024771 y := w205679 h.w898148
  refine h.w584839 hu ?_
  obtain ⟨pb, hgen, hdim⟩ := hP.w722859
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have w157548 : ∀ i, (minpolyDiv F⟮η.T⟯ y).coeff i ∈ W := by
    set N := (minpolyDiv F⟮η.T⟯ y).natDegree + 1
    suffices ∀ k i, N ≤ i + k → (minpolyDiv F⟮η.T⟯ y).coeff i ∈ W from fun i => this N i (by omega)
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
    | succ k ih =>
      intro i hi
      rw [coeff_minpolyDiv, hP.v980292, coeff_map]
      refine add_mem ?_ (mul_mem (ih (i + 1) (by omega)) h.w472990)
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      exact h.w713358 (h.w227113 _)
  rw [← pb.basis.traceDual.sum_repr u]
  refine Subring.sum_mem W.toSubring fun i _ => ?_
  rw [Basis.traceDual_repr_apply, Basis.traceDual_powerBasis_eq, Algebra.smul_def,
    Algebra.traceForm_apply, PowerBasis.coe_basis, hgen, hP.v980292, derivative_map, w010648,
    div_eq_mul_inv]
  refine mul_mem ?_ (mul_mem (w157548 _) h.w368504)
  have hi : (i : ℕ) < η.v838020 := by
    have h2 := i.2
    rw [Frame.v838020, ← hP.natDegree_eq, ← hdim]
    exact h2
  rw [v024771.w412264 (IsIntegral.mul hu (IsIntegral.pow hy _)), ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]
  exact h.w713358 (ht _ hi)

omit [NumberField F] in
theorem w121493 (h : w309741 η.T y G) (hG : w856334 G.natDegree G) : η.v702672 1 y := by
  refine w185986 h.monic h.aeval_eq_zero fun j => ?_
  rcases eq_or_ne (G.coeff j) 0 with h0 | h0
  · simp [h0]
  · have := hG _ j (leadingCoeff_ne_zero.2 h0)
    omega

end Frame

end w439130.w250134
