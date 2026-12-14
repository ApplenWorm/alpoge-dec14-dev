import P.M39943

noncomputable section
namespace w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K]

private theorem w715625 {L ι : Type*} [Field L] [Infinite L] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι L) {u : L} (hu : u ≠ 0) : (u • M).charpoly = M.charpoly.scaleRoots u := by
  refine eq_of_infinite_eval_eq _ _ ?_
  convert Set.infinite_univ (α := L)
  refine Set.eq_univ_of_forall fun z => ?_
  have hz : z = u * (u⁻¹ * z) := by field_simp
  have key := scaleRoots_eval₂_mul (RingHom.id L) (u⁻¹ * z) u (p := M.charpoly)
  simp only [eval₂_id, RingHom.id_apply] at key
  rw [Set.mem_ofPred_eq, hz, key, Matrix.eval_charpoly, Matrix.eval_charpoly, Matrix.charpoly_natDegree_eq_dim,
    ← Matrix.det_smul, smul_sub]
  congr 2
  ext i j
  simp only [Matrix.scalar_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem w210619 {L S κ : Type*} [Field L] [Ring S] [Algebra L S] [Fintype κ]
    [DecidableEq κ] (b : Basis κ L S) (w : S) (c : L) :
    (Algebra.leftMulMatrix b w).charpoly.eval c = Algebra.norm L (algebraMap L S c - w) := by
  rw [Algebra.norm_eq_matrix_det b, map_sub, AlgHom.commutes, Matrix.eval_charpoly,
    Matrix.algebraMap_eq_diagonal]
  rfl

private theorem w054300 {L Ω ι : Type*} [Field L] [Infinite L] [Field Ω]
    [Algebra L Ω] [FiniteDimensional L Ω] [Fintype ι] [DecidableEq ι] (b : Basis ι L Ω) (x : Ω) :
    ∃ k : ℕ, (Algebra.leftMulMatrix b x).charpoly = minpoly L x ^ k := by
  have hx : IsIntegral L x := Algebra.IsIntegral.isIntegral x
  let pb := adjoin.powerBasis hx
  refine ⟨Fintype.card (Free.ChooseBasisIndex L⟮x⟯ Ω), eq_of_infinite_eval_eq _ _ ?_⟩
  convert Set.infinite_univ (α := L)
  refine Set.eq_univ_of_forall fun c => ?_
  have w159613 : minpoly L x = (Algebra.leftMulMatrix pb.basis pb.gen).charpoly := by
    rw [charpoly_leftMulMatrix, adjoin.powerBasis_gen, minpoly_gen]
  have hsplit : algebraMap L Ω c - x =
      algebraMap L⟮x⟯ Ω (algebraMap L L⟮x⟯ c - AdjoinSimple.gen L x) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [Set.mem_ofPred_eq, eval_pow, w159613, w210619, w210619, hsplit,
    ← Algebra.norm_norm (S := L⟮x⟯), Algebra.norm_algebraMap_of_basis (Free.chooseBasis L⟮x⟯ Ω), map_pow,
    adjoin.powerBasis_gen]

private theorem w356760 {R L Ω ι : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field L] [Infinite L] [Algebra R L] [IsFractionRing R L] [Field Ω] [Algebra L Ω]
    [Algebra R Ω] [IsScalarTower R L Ω] [FiniteDimensional L Ω] [Fintype ι] [DecidableEq ι]
    (b : Basis ι L Ω) {x : Ω} (hx : IsIntegral R x) (j : ℕ) :
    ∃ r : R, algebraMap R L r = (Algebra.leftMulMatrix b x).charpoly.coeff j := by
  obtain ⟨k, hk⟩ := w054300 b x
  rw [hk, minpoly.isIntegrallyClosed_eq_field_fractions' L hx, ← Polynomial.map_pow, coeff_map]
  exact ⟨_, rfl⟩

open IntermediateField.algebraAdjoinAdjoin in
private theorem w055712 {Ω ι : Type*} [Field Ω] [Algebra w340002 Ω] {t : Ω}
    (ht : Transcendental w340002 t) [FiniteDimensional w340002⟮t⟯ Ω] [Fintype ι] [DecidableEq ι]
    (b : Basis ι w340002⟮t⟯ Ω) {x : Ω} (hx : IsIntegral (Algebra.adjoin w340002 {t}) x) (j : ℕ) :
    ∃ q : w340002[X], aeval t q = ((Algebra.leftMulMatrix b x).charpoly.coeff j : Ω) := by
  have : IsIntegrallyClosed (Algebra.adjoin w340002 {t}) :=
    IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental (R := w340002) (S := Ω) t ht).toRingEquiv
  have : Infinite w340002 := Infinite.of_injective _ Nat.cast_injective
  have : Infinite w340002⟮t⟯ := Infinite.of_injective _ (algebraMap w340002 w340002⟮t⟯).injective
  obtain ⟨r, hr⟩ := w356760 b hx j
  obtain ⟨q, hq⟩ := Algebra.adjoin_mem_exists_aeval w340002 t r.2
  exact ⟨q, hq.trans (congrArg (fun z : w340002⟮t⟯ => (z : Ω)) hr)⟩

private theorem w513291 {R : Type*} [CommRing R] {g : R[X]} (hg : g.Monic) (A : R[X])
    (k l : Fin (AdjoinRoot.powerBasis' hg).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A) k l =
      (A * X ^ (l : ℕ) %ₘ g).coeff k := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X]
  dsimp only
  rw [← map_pow, ← map_mul]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg _ k).trans (by rw [AdjoinRoot.modByMonicHom_mk])

theorem w653402 {δ : ℕ} {Λ : ℝ} (M : v827334 K δ Λ) (i : K →+* w340002) {Ω : Type} [Field Ω]
    [Algebra w340002 Ω] (C : w569116 Ω) (y : Ω) (A : (𝓞 K)[X][X]) (n : ℕ) (hgen : M.w597018 i C y)
    (hint : IsIntegral (Algebra.adjoin w340002 {C.t})
      (v080867 ((algebraMap w340002 Ω).comp i) C.t y A / v080867 ((algebraMap w340002 Ω).comp i) C.t y (.C M.Δ) ^ n))
    (j : ℕ) :
    M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((w458789 M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K) := by
  classical
  set N := M.g.natDegree with hN
  set ψ : 𝓞 K →+* w340002 := i.comp (algebraMap (𝓞 K) K) with hψ
  have : FiniteDimensional w340002⟮C.t⟯ Ω := C.finite
  let φ : (𝓞 K)[X] →+* w340002⟮C.t⟯ := (aeval (AdjoinSimple.gen w340002 C.t)).toRingHom.comp (mapRingHom ψ)
  have hφ : ∀ P, algebraMap w340002⟮C.t⟯ Ω (φ P) = aeval C.t (P.map ψ) := fun P => by
    have h := aeval_algebraMap_apply (R := w340002) Ω (AdjoinSimple.gen w340002 C.t) (P.map ψ)
    rw [AdjoinSimple.algebraMap_gen] at h
    exact h.symm
  set ev := v080867 ((algebraMap w340002 Ω).comp i) C.t y with w046820
  have hcomp : (algebraMap w340002⟮C.t⟯ Ω).comp φ =
      eval₂RingHom (((algebraMap w340002 Ω).comp i).comp (algebraMap (𝓞 K) K)) C.t :=
    RingHom.ext fun Q => by rw [RingHom.comp_apply, hφ, aeval_def, eval₂_map]; rfl
  have w000881 : ∀ P : (𝓞 K)[X][X], ev P = (P.map φ).eval₂ (algebraMap w340002⟮C.t⟯ Ω) y := fun P => by
    rw [eval₂_map, hcomp]
    rfl
  have w245098 : ∀ P, ev (P %ₘ M.g) = ev P := fun P => by
    conv_rhs => rw [← modByMonic_add_div P M.g]
    simp only [w046820, v080867, eval₂_add, eval₂_mul]
    rw [show M.g.eval₂ _ y = 0 from hgen.1, zero_mul, add_zero]
  have hy : IsIntegral w340002⟮C.t⟯ y := Algebra.IsIntegral.isIntegral y
  have htop : w340002⟮C.t⟯⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := w340002), adjoin_simple_adjoin_simple]
    exact hgen.2.1
  let pb : PowerBasis w340002⟮C.t⟯ Ω := (adjoin.powerBasis hy).map ((equivOfEq htop).trans topEquiv)
  have hdim : pb.dim = N := by rw [← pb.finrank]; exact hgen.2.2
  let b : Basis (Fin N) w340002⟮C.t⟯ Ω := pb.basis.reindex (finCongr hdim)
  have hb : ∀ k : Fin N, b k = y ^ (k : ℕ) := fun k => by
    rw [Basis.reindex_apply, PowerBasis.coe_basis]
    simp [pb]
  have hrep : ∀ Q : (𝓞 K)[X][X], Q.natDegree < N → ∀ k : Fin N, b.repr (ev Q) k = φ (Q.coeff k) := by
    intro Q hQ k
    have hsum : ev Q = ∑ l : Fin N, φ (Q.coeff l) • b l := by
      rw [w000881, eval₂_eq_sum_range' _ (natDegree_map_le.trans_lt hQ), Finset.sum_range]
      simp only [hb, coeff_map, Algebra.smul_def]
    rw [hsum, b.repr_sum_self]
  have w841431 : Algebra.leftMulMatrix b (ev A) =
      ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' M.monic).basis (AdjoinRoot.mk M.g A)).map φ :
        Matrix (Fin N) (Fin N) w340002⟮C.t⟯) := by
    refine Matrix.ext fun k l => ?_
    have hN1 : M.g ≠ 1 := fun h => by
      have := k.2
      simp [hN, h] at this
    erw [Matrix.map_apply]
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb]
    have e1 : ev A * y ^ (l : ℕ) = ev (A * X ^ (l : ℕ) %ₘ M.g) := by
      rw [w245098]
      simp [w046820, v080867, eval₂_mul, eval₂_X_pow]
    rw [e1, hrep _ (natDegree_modByMonic_lt _ M.monic hN1)]
    exact congrArg φ (w513291 M.monic A k l).symm
  have hinj := transcendental_iff_injective.mp C.transcendental
  have w680781 : Function.Injective ψ := i.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have w088145 : φ M.Δ ≠ 0 := fun h => M.ne_zero <| (Polynomial.map_injective ψ w680781) <| hinj <| by
    rw [← hφ, h, map_zero, Polynomial.map_zero, map_zero]
  have hc : ev (.C M.Δ) = algebraMap w340002⟮C.t⟯ Ω (φ M.Δ) := by rw [w000881, Polynomial.map_C, eval₂_C]
  set u : w340002⟮C.t⟯ := (φ M.Δ ^ n)⁻¹ with hu
  have hs : ev A / ev (.C M.Δ) ^ n = u • ev A := by
    rw [hc, Algebra.smul_def, hu, map_inv₀, map_pow, div_eq_inv_mul]
  have hchar : (Algebra.leftMulMatrix b (ev A)).charpoly = (w458789 M.g A M.monic).map φ := by
    rw [w841431]
    exact Matrix.charpoly_map _ _
  obtain ⟨q, hq⟩ := w055712 C.transcendental b hint j
  rw [hs, map_smul, w715625 _ (inv_ne_zero (pow_ne_zero _ w088145)), coeff_scaleRoots,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hchar, coeff_map] at hq
  set c := (w458789 M.g A M.monic).coeff j with w215133
  have hL : φ c = φ c * u ^ (N - j) * φ M.Δ ^ (n * (N - j)) := by
    rw [hu, pow_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero _ w088145), one_pow, mul_one]
  have key : c.map ψ = q * M.Δ.map ψ ^ (n * (N - j)) := hinj <| by
    rw [← hφ, hL, map_mul (algebraMap w340002⟮C.t⟯ Ω) (φ c * u ^ (N - j)), map_pow, hφ, map_mul (aeval C.t),
      map_pow, hq]
    rfl
  rw [← map_dvd_map' i, Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map, ← hψ, key]
  exact Dvd.intro_left q rfl

end w439130.w845435
