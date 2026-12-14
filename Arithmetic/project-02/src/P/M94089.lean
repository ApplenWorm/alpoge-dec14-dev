import P.M91589

noncomputable section

open Set Module

open scoped IntermediateField.algebraAdjoinAdjoin

namespace w439130.w705092.v746865

section w414406

variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero K]

open KaehlerDifferential in
private theorem w568333 {ι : Type} {x : ι → K}
    (hx : IsTranscendenceBasis F x) : ∃ b : Basis ι K Ω[K⁄F], ∀ i, b i = D F K (x i) := by
  classical
  let : Algebra (MvPolynomial ι F) K := (MvPolynomial.aeval x).toAlgebra
  have : IsScalarTower F (MvPolynomial ι F) K :=
    IsScalarTower.of_algebraMap_eq fun c => ((MvPolynomial.aeval x).commutes c).symm
  have : FaithfulSMul (MvPolynomial ι F) K :=
    (faithfulSMul_iff_algebraMap_injective _ K).mpr hx.1
  let : Algebra (FractionRing (MvPolynomial ι F)) K := FractionRing.liftAlgebra _ K
  have : CharZero (FractionRing (MvPolynomial ι F)) :=
    (algebraMap (FractionRing (MvPolynomial ι F)) K).charZero
  have : Algebra.IsAlgebraic (MvPolynomial ι F) K := by
    have := hx.isAlgebraic
    exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq (S := Algebra.adjoin F (range x)) (B := K)
      hx.1.aevalEquiv.toRingEquiv.toRingHom (RingHom.id K) hx.1.aevalEquiv.surjective
      Function.injective_id (RingHom.ext hx.1.algebraMap_aevalEquiv)
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial ι F)) K :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective (MvPolynomial ι F) _)
  have : Algebra.IsSeparable (FractionRing (MvPolynomial ι F)) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale (FractionRing (MvPolynomial ι F)) K :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale (MvPolynomial ι F) K :=
    Algebra.FormallyEtale.comp _ (FractionRing (MvPolynomial ι F)) _
  refine ⟨((mvPolynomialBasis F ι).baseChange K).map
    (tensorKaehlerEquivOfFormallyEtale F (MvPolynomial ι F) K), fun i => ?_⟩
  rw [Basis.map_apply, Basis.baseChange_apply, mvPolynomialBasis_apply,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D]
  congr 1
  exact MvPolynomial.aeval_X x i

private theorem w656541 {ι : Type} {x : ι → K}
    (hx : IsTranscendenceBasis F x) (D : Derivation F K K) (h : ∀ i, D (x i) = 0) : D = 0 := by
  obtain ⟨b, hb⟩ := w568333 hx
  have hD : D.liftKaehlerDifferential = 0 := b.ext fun i => by
    rw [hb, Derivation.liftKaehlerDifferential_comp_D, h, LinearMap.zero_apply]
  ext a
  rw [← D.liftKaehlerDifferential_comp_D, hD, LinearMap.zero_apply, Derivation.zero_apply]

private theorem w877873 {ι : Type} {x : ι → K}
    (hx : IsTranscendenceBasis F x) (v : ι → K) : ∃ D : Derivation F K K, ∀ i, D (x i) = v i := by
  obtain ⟨b, hb⟩ := w568333 hx
  refine ⟨(b.constr K v).compDer (KaehlerDifferential.D F K), fun i => ?_⟩
  show b.constr K v (KaehlerDifferential.D F K (x i)) = v i
  rw [← hb, Basis.constr_basis]

private def w553278 {ι : Type} {x : ι → K} (hx : IsTranscendenceBasis F x) :
    Derivation F K K ≃ₗ[K] (ι → K) :=
  LinearEquiv.ofBijective
    { toFun := fun D i => D (x i)
      map_add' := fun D E => by ext i; simp
      map_smul' := fun c D => by ext i; simp }
    ⟨fun D E h => sub_eq_zero.mp <| w656541 hx (D - E) fun i => by
        simpa [sub_eq_zero] using congrFun h i,
     fun v => (w877873 hx v).imp fun _ hD => funext hD⟩

private theorem w349977 {ι : Type} {x : ι → K} (hx : IsTranscendenceBasis F x)
    (D : Derivation F K K) (i : ι) : w553278 hx D i = D (x i) := rfl

end w414406

variable {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}

private theorem w143899 {x : Fin n → K} (hx : IsTranscendenceBasis k x) :
    ∃ D : Basis (Fin n) K (Derivation k K K), ∀ i j, D j (x i) = if i = j then 1 else 0 :=
  ⟨(Pi.basisFun K (Fin n)).map (w553278 hx).symm, fun i j => by
    have := congrFun ((w553278 hx).apply_symm_apply (Pi.basisFun K (Fin n) j)) i
    simpa [w349977, Pi.single_apply] using this⟩

private theorem w087026 (D : Basis (Fin n) K (Derivation k K K)) :
    ∃ x : Fin n → K, IsTranscendenceBasis k x := by
  classical
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' k K
  have hrank : Module.rank K (ι → K) = n := by
    rw [← (w553278 hx).rank_eq, rank_eq_card_basis D, Fintype.card_fin]
  have hfin : Finite ι := by
    have := (Pi.linearIndependent_single_one ι K).cardinal_le_rank
    rw [hrank] at this
    exact Cardinal.lt_aleph0_iff_finite.mp (this.trans_lt (Cardinal.natCast_lt_aleph0))
  have := Fintype.ofFinite ι
  have hcard : Fintype.card ι = n := by
    rw [rank_fun'] at hrank
    exact_mod_cast hrank
  exact ⟨x ∘ (Fintype.equivFinOfCardEq hcard).symm, hx.comp_equiv _⟩

omit [CharZero K] in
private theorem w475537 {x : Fin n → K} (hx : IsTranscendenceBasis k x)
    {d : ℕ} (y : Fin d → K) (hy : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K) :
    ∃ b : Fin n → Fin d, IsTranscendenceBasis k (y ∘ b) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range y)) K :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (range y)) (IntermediateField.adjoin k (range y)) K
  obtain ⟨t, w082701, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (range y)
  have hcard : Cardinal.mk t = Cardinal.mk (Fin n) := by
    rw [ht.cardinalMk_eq_trdeg, hx.cardinalMk_eq_trdeg]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard.symm
  choose b hb using fun j => w082701 (e j).2
  refine ⟨b, ?_⟩
  have : y ∘ b = ((↑) : t → K) ∘ e := funext fun j => hb j
  rw [this]
  exact ht.comp_equiv e

omit [CharZero K] in
private theorem w958943 (D : Basis (Fin n) K (Derivation k K K)) (E : Derivation k K K) (a : K) :
    E a = ∑ j, D.repr E j * D j a := by
  let ev : Derivation k K K →+ K :=
    { toFun := fun E => E a, map_zero' := by simp, map_add' := fun _ _ => by simp }
  simpa [ev, D.sum_repr] using map_sum ev (fun j => D.repr E j • D j) Finset.univ

private theorem w944177 {z : Fin n → K} (hz : IsTranscendenceBasis k z)
    (D : Basis (Fin n) K (Derivation k K K)) : v511422 D z ≠ 0 := by
  have h : v511422 D z = (Pi.basisFun K (Fin n)).det (D.map (w553278 hz)) := by
    rw [Basis.det_apply]
    unfold v511422
    congr 1
  rw [h]
  exact ((Pi.basisFun K (Fin n)).isUnit_det _).ne_zero

private theorem w002145 {z : Fin n → K} (D : Basis (Fin n) K (Derivation k K K))
    (h : v511422 D z ≠ 0) : Algebra.IsAlgebraic (IntermediateField.adjoin k (range z)) K := by
  classical
  set L := IntermediateField.adjoin k (range z)
  refine ⟨fun t => ?_⟩
  by_contra ht
  have hind : AlgebraicIndepOn L id ({t} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨t, rfl⟩ : ({t} : Set K))).mpr ht
  obtain ⟨s, w082701, hs⟩ := exists_isTranscendenceBasis_superset hind
  obtain ⟨E, hE⟩ := w877873 hs fun i => if (i : K) = t then 1 else 0
  set E' : Derivation k K K := E.restrictScalars k
  have hz : ∀ i, E' (z i) = 0 := fun i => by
    have : z i = algebraMap L K ⟨z i, IntermediateField.subset_adjoin k _ (mem_range_self i)⟩ := rfl
    rw [Derivation.restrictScalars_apply, this, Derivation.map_algebraMap]
  have hmul : Matrix.mulVec (Matrix.of fun i j => D j (z i)) (fun j => D.repr E' j) = 0 := by
    ext i
    rw [Pi.zero_apply, ← hz i, w958943 D E' (z i)]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hc := Matrix.eq_zero_of_mulVec_eq_zero h hmul
  have w076856 : E' = 0 := by
    rw [← D.sum_repr E']
    simp [show ∀ j, D.repr E' j = 0 from fun j => congrFun hc j]
  have h1 := hE ⟨t, w082701 rfl⟩
  simp only [ite_true] at h1
  have h2 : E' t = 0 := by rw [w076856]; rfl
  rw [Derivation.restrictScalars_apply] at h2
  exact one_ne_zero (h1.symm.trans h2)

private theorem w283464 {x : Fin n → K} (hx : IsTranscendenceBasis k x)
    (D : Basis (Fin n) K (Derivation k K K)) {z : Fin n → K} (h : v511422 D z ≠ 0) :
    IsTranscendenceBasis k z := by
  obtain ⟨b, hb⟩ := w475537 hx z (w002145 D h)
  have hinj : Function.Injective b := fun i j hij => hb.1.injective (by simp [hij])
  exact (isTranscendenceBasis_equiv (Equiv.ofBijective b (Finite.injective_iff_bijective.mp hinj))).mp hb

omit [CharZero K] in
private theorem w324414 (D D' : Basis (Fin n) K (Derivation k K K)) :
    ∃ c ≠ (0 : K), ∀ u, w927390 D' u = c * w927390 D u := by
  refine ⟨D.det D', (D.isUnit_det D').ne_zero, fun u => ?_⟩
  unfold w927390
  rw [Basis.det_apply, ← Matrix.det_transpose (D.toMatrix D'), ← Matrix.det_mul]
  congr 1
  ext a i
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Basis.toMatrix_apply]
  rw [w958943 D (D' a) (u i), Finset.sum_div]
  simp [mul_div_assoc]

theorem w033998 : w857359 := by
  intro k K _ _ _ _ n
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine ⟨fun ξ hξ => w143899 hξ, fun D => ?_⟩
  obtain ⟨x, hx⟩ := w087026 D
  exact ⟨fun d y hy => w475537 hx y hy,
    fun _ z => ⟨fun hz => w944177 hz D, w283464 hx D⟩,
    fun D' => w324414 D D'⟩

end w439130.w705092.v746865
