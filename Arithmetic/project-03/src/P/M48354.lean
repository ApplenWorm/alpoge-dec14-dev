module
public import P.M33268
public import P.M09964
public import P.M82382

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {R S : Type} [CommRing R] [CommRing S]

def w454873 (n : ℕ) (G P : R[X]) : R := ∑ j ∈ Finset.range n, ((P * X ^ j) %ₘ G).coeff j

def w109326 (n m : ℕ) (G : R[X][Y]) (π : R[X]) (P : R[X][Y]) : R[X] :=
  w454873 m (π.map C - C X) ((w454873 n G P).map C)

private theorem w338565 {m : ℕ} (hm : 0 < m) {π : R[X]} (hπ : w829881 m π) :
    (π.map C - C X : R[X][X]).Monic := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact monic_of_subsingleton _
  refine (hπ.v730958.map C).sub_of_left ?_
  rw [degree_C X_ne_zero, degree_map_eq_of_injective C_injective, degree_eq_natDegree hπ.v730958.ne_zero,
    hπ.v416253]
  exact_mod_cast hm

theorem w835322 (f : R →+* S) (n : ℕ) {G : R[X]} (hG : G.Monic) (P : R[X]) :
    w454873 n (G.map f) (P.map f) = f (w454873 n G P) := by
  simp only [w454873, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← coeff_map, map_modByMonic f hG, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

theorem w744016 (f : R →+* S) {n m : ℕ} (hm : 0 < m) {G : R[X][Y]} (hG : G.Monic) {π : R[X]}
    (hπ : w829881 m π) (P : R[X][Y]) :
    w109326 n m (G.map (mapRingHom f)) (π.map f) (P.map (mapRingHom f)) = (w109326 n m G π P).map f := by
  unfold w109326
  have e1 : ((π.map f).map C - C X : S[X][X]) = (π.map C - C X).map (mapRingHom f) := by
    rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, map_C, coe_mapRingHom, Polynomial.map_X,
      mapRingHom_comp_C]
  have e2 : ((mapRingHom f) (w454873 n G P)).map C = ((w454873 n G P).map C).map (mapRingHom f) := by
    rw [Polynomial.map_map, mapRingHom_comp_C, coe_mapRingHom, Polynomial.map_map]
  rw [w835322 (mapRingHom f) n hG P, e1, e2, w835322 (mapRingHom f) m (w338565 hm hπ),
    coe_mapRingHom]

theorem w332127 {k K : Type} [Field k] [Field K] [Algebra k K] (pb : PowerBasis k K) (P : k[X]) :
    Algebra.trace k K (aeval pb.gen P) = w454873 pb.dim (minpoly k pb.gen) P := by
  classical
  have w295639 := minpoly.monic pb.isIntegral_gen
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace, w454873, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlt : ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen).natDegree < pb.dim := by
    exact (natDegree_modByMonic_lt _ w295639 (minpoly.ne_one _ _)).trans_eq pb.natDegree_minpoly
  have hsum : aeval pb.gen P * pb.basis j =
      ∑ i : Fin pb.dim, ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen).coeff i • pb.basis i := by
    have e : aeval pb.gen P * pb.gen ^ (j : ℕ) = aeval pb.gen ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen) := by
      rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _), map_mul, map_pow, aeval_X]
    simp only [pb.coe_basis]
    rw [e, aeval_eq_sum_range' hlt,
      Fin.sum_univ_eq_sum_range (fun i => ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen).coeff i • pb.gen ^ i)]
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hsum, Basis.repr_sum_self]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {x y : K} {G : k[X][Y]} {n m : ℕ} {π : k[X]}

theorem w309741.w795593 (h : w309741 x y G) (hm : 0 < m) (hπ : w829881 m π) :
    Transcendental k (aeval x π) :=
  h.transcendental.aeval π (by rw [hπ.v416253]; omega) (by rw [hπ.v730958.leadingCoeff]; exact one_mem _)

private theorem w105846 (x : K) (π : k[X]) :
    (π.map C - C X).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom =
      π.map (algebraMap k k⟮aeval x π⟯) - C (AdjoinSimple.gen k (aeval x π)) := by
  rw [Polynomial.map_sub, Polynomial.map_map, map_C]
  congr 2
  · ext c
    simp
  · simp

private theorem w930418 (x : K) (π : k[X]) :
    aeval x (π.map (algebraMap k k⟮aeval x π⟯) - C (AdjoinSimple.gen k (aeval x π))) = 0 := by
  rw [map_sub, aeval_map_algebraMap, aeval_C, AdjoinSimple.algebraMap_gen, sub_self]

private theorem w573612 (hx : Transcendental k x) (hm : 0 < m) (hπ : w829881 m π) :
    Irreducible (π.map (algebraMap k k⟮aeval x π⟯) - C (AdjoinSimple.gen k (aeval x π))) := by
  set f : RatFunc k := algebraMap k[X] (RatFunc k) π with hf
  have hfC : ¬∃ c, f = RatFunc.C c := by
    rintro ⟨c, hc⟩
    rw [hf, ← RatFunc.algebraMap_C] at hc
    have := congrArg natDegree (IsFractionRing.injective k[X] (RatFunc k) hc)
    rw [natDegree_C, hπ.v416253] at this
    omega
  let ι : RatFunc k →ₐ[k] K := (k⟮x⟯).val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom
  have hι : ι f = aeval x π := by
    simp [ι, hf, RatFunc.algEquivOfTranscendental_algebraMap]
  have w428092 : k⟮f⟯.map ι = k⟮aeval x π⟯ := by
    rw [adjoin_map, Set.image_singleton, hι]
  let φ : k⟮f⟯ ≃ₐ[k] k⟮aeval x π⟯ := (equivMap k⟮f⟯ ι).trans (equivOfEq w428092)
  have hφ : ∀ u, (φ u : K) = ι u := fun u => rfl
  have hirr := (MulEquiv.irreducible_iff (mapEquiv φ.toRingEquiv).toMulEquiv).2 (f.irreducible_minpolyX hfC)
  have hnum : f.num = π := by rw [hf, RatFunc.num_algebraMap]
  have hden : f.denom = 1 := by rw [hf, RatFunc.denom_algebraMap]
  convert hirr using 1
  rw [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, mapEquiv_apply, RatFunc.minpolyX, hnum, hden,
    Polynomial.map_one, mul_one, Polynomial.map_sub, Polynomial.map_map, map_C]
  congr 2
  · ext c
    simp
  · ext
    simp [hφ, ← hι]

private theorem w808401 (hx : Transcendental k x) (hm : 0 < m) (hπ : w829881 m π) :
    minpoly k⟮aeval x π⟯ x = (π.map C - C X).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom := by
  have w295639 := (w338565 hm hπ).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom
  rw [w105846] at w295639 ⊢
  exact (minpoly.eq_of_irreducible_of_monic (w573612 hx hm hπ) (w930418 x π) w295639).symm

private theorem w456080 (hm : 0 < m) (hπ : w829881 m π) : IsIntegral k⟮aeval x π⟯ x := by
  have w295639 := (w338565 hm hπ).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom
  rw [w105846] at w295639
  exact ⟨_, w295639, by rw [← aeval_def]; exact w930418 x π⟩

private theorem w955120 (hx : Transcendental k x) (hm : 0 < m) (hπ : w829881 m π) :
    finrank k⟮aeval x π⟯ k⟮aeval x π⟯⟮x⟯ = m := by
  rw [adjoin.finrank (w456080 hm hπ), w808401 hx hm hπ,
    (w338565 hm hπ).natDegree_map, natDegree_sub_C, natDegree_map_eq_of_injective C_injective,
    hπ.v416253]

private theorem w743999 (x : K) (π : k[X]) :
    (k⟮aeval x π⟯⟮x⟯).restrictScalars k = k⟮x⟯ := by
  rw [adjoin_simple_adjoin_simple]
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (Set.subset_insert _ _))
  rintro _ (rfl | rfl)
  · rw [← AdjoinSimple.algebraMap_gen k x, aeval_algebraMap_apply]
    exact SetLike.coe_mem _
  · exact mem_adjoin_simple_self k _

private def w597364 (x : K) (π : k[X]) : k⟮x⟯ ≃+* k⟮aeval x π⟯⟮x⟯ :=
  have hmem : ∀ a : K, a ∈ k⟮x⟯ ↔ a ∈ k⟮aeval x π⟯⟮x⟯ := fun a => by
    rw [← w743999 x π, mem_restrictScalars]
  { toFun := fun a => ⟨a, (hmem a).1 a.2⟩
    invFun := fun b => ⟨b, (hmem b).2 b.2⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
    map_mul' := fun _ _ => Subtype.ext (by simp)
    map_add' := fun _ _ => Subtype.ext (by simp) }

private theorem w309741.w891577 (h : w309741 x y G) (P : k[X][Y]) :
    Algebra.trace k⟮x⟯ K (aevalAeval x y P) = aeval (AdjoinSimple.gen k x) (w454873 G.natDegree G P) := by
  obtain ⟨pb, hgen, hdim⟩ := h.w722859
  rw [← w010648, ← hgen, w332127, hgen, h.v980292, hdim, w835322 _ _ h.monic]
  rfl

private theorem w309741.w155580 (h : w309741 x y G) (hn : w829881 n G) :
    finrank k⟮aeval x π⟯⟮x⟯ K = n := by
  rw [← Algebra.finrank_eq_of_equiv_equiv (w597364 x π) (RingEquiv.refl K) (by ext; rfl),
    ← h.natDegree_eq, hn.v416253]

theorem w309741.w361461 (h : w309741 x y G) (hn : w829881 n G) (w143865 : 0 < n) (hm : 0 < m)
    (hπ : w829881 m π) : finrank k⟮aeval x π⟯ K = n * m := by
  have hE := h.w155580 (π := π) hn
  rw [← Module.finrank_mul_finrank k⟮aeval x π⟯ k⟮aeval x π⟯⟮x⟯ K, w955120 h.transcendental hm hπ,
    hE, mul_comm]

theorem w309741.w104493 (h : w309741 x y G) (hn : w829881 n G) (w143865 : 0 < n) (hm : 0 < m)
    (hπ : w829881 m π) (P : k[X][Y]) :
    algebraMap k⟮aeval x π⟯ K (Algebra.trace k⟮aeval x π⟯ K (aevalAeval x y P)) =
      aeval (aeval x π) (w109326 n m G π P) := by
  have hint := w456080 (x := x) hm hπ
  have := adjoin.finiteDimensional hint
  have hE := h.w155580 (π := π) hn
  have : FiniteDimensional k⟮aeval x π⟯⟮x⟯ K := Module.finite_of_finrank_pos (by rw [hE]; exact w143865)
  set Q := w454873 n G P
  have : Module.Free k⟮aeval x π⟯ k⟮aeval x π⟯⟮x⟯ := Module.Free.of_divisionRing _ _
  have : Module.Free k⟮aeval x π⟯⟮x⟯ K := Module.Free.of_divisionRing _ _
  have w660186 : Algebra.trace k⟮aeval x π⟯⟮x⟯ K (aevalAeval x y P) =
      aeval (AdjoinSimple.gen k⟮aeval x π⟯ x) (Q.map (algebraMap k k⟮aeval x π⟯)) := by
    apply (algebraMap k⟮aeval x π⟯⟮x⟯ K).injective
    rw [Algebra.trace_eq_of_equiv_equiv (w597364 x π).symm (RingEquiv.refl K) (by ext; rfl),
      RingEquiv.symm_symm, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, aeval_map_algebraMap]
    change algebraMap k⟮x⟯ K _ = _
    rw [RingEquiv.refl_apply, h.w891577, hn.v416253, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hQ : Q.map (algebraMap k k⟮aeval x π⟯) = (Q.map C).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom := by
    rw [Polynomial.map_map]
    congr 1
    ext c
    simp
  have hpb := w332127 (adjoin.powerBasis hint) (Q.map (algebraMap k k⟮aeval x π⟯))
  rw [adjoin.powerBasis_gen, minpoly_gen, adjoin.powerBasis_dim, w808401 h.transcendental hm hπ,
    (w338565 hm hπ).natDegree_map, natDegree_sub_C, natDegree_map_eq_of_injective C_injective,
    hπ.v416253, hQ, w835322 _ _ (w338565 hm hπ)] at hpb
  rw [← Algebra.trace_trace (S := k⟮aeval x π⟯⟮x⟯), w660186, hQ, hpb, ← AdjoinSimple.algebraMap_gen k (aeval x π),
    aeval_algebraMap_apply]
  rfl

end w439130.w250134
