import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace w165256

open w439130.w902588

section Ord

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

omit [w030724 k F] in
theorem v511322 (P : w877358 k F) : P.v121985 0 = 0 := by
  have h : P.w600707 0 = 0 := by
    unfold w877358.w600707
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨b, hb⟩
    have hm : b + 1 ∈ {n : ℕ | ∃ h : (0 : F) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
      ⟨P.R.zero_mem, Ideal.zero_mem _⟩
    have := hb hm
    omega
  simp [w877358.v121985, h, P.R.zero_mem]

theorem v976526 (hL : w325526) (P : w877358 k F) : P.v121985 1 = 0 := by
  simpa using hL.w041664 k F P 1 one_ne_zero

theorem w926864 (hL : w325526) (P : w877358 k F) {a : F} (ha : a ≠ 0) :
    P.v121985 a⁻¹ = -P.v121985 a := by
  have h := hL.w633397 k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, v976526 hL] at h
  omega

theorem v182947 (hL : w325526) (P : w877358 k F) {a : F} (ha : a ≠ 0) (n : ℕ) :
    P.v121985 (a ^ n) = n * P.v121985 a := by
  induction n with
  | zero => simp [v976526 hL]
  | succ n ih =>
    rw [pow_succ, hL.w633397 k F P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem v674953 (hL : w325526) (P : w877358 k F) (a : F) : a ∈ P.R ↔ P.v494659 0 a :=
  hL.w130204 k F P a

theorem w058150 (hL : w325526) (P : w877358 k F) {m n : ℤ} {a b : F} (ha : P.v494659 m a)
    (hb : P.v494659 n b) : P.v494659 (m + n) (a * b) := by
  rcases ha with ha | ha
  · left; simp [ha]
  rcases hb with hb | hb
  · left; simp [hb]
  by_cases ha0 : a = 0
  · left; simp [ha0]
  by_cases w055743 : b = 0
  · left; simp [w055743]
  right
  rw [hL.w633397 k F P a b ha0 w055743]
  omega

theorem w778331 (hL : w325526) (P : w877358 k F) {n : ℤ} {a b : F} (ha : P.v494659 n a)
    (hb : P.v494659 n b) : P.v494659 n (a + b) :=
  hL.w252861 k F P n a b ha hb

omit [w030724 k F] in
theorem w826404 (P : w877358 k F) {m n : ℤ} {a : F} (ha : P.v494659 m a) (h : n ≤ m) : P.v494659 n a := by
  rcases ha with ha | ha
  · exact Or.inl ha
  · exact Or.inr (le_trans h ha)

theorem w133803 (hL : w325526) (P : w877358 k F) (c : k) : P.v494659 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [hL.w041664 k F P c hc]

theorem w290216 (hL : w325526) (P : w877358 k F) {n : ℤ} (c : k) {a : F}
    (ha : P.v494659 n a) : P.v494659 n (algebraMap k F c * a) := by
  simpa using w058150 hL P (w133803 hL P c) ha

theorem w621548 (hL : w325526) (P : w877358 k F) {n : ℤ} {a : F} (ha : P.v494659 n a) :
    P.v494659 n (-a) := by
  have h := w290216 hL P (-1) ha
  simpa using h

theorem w305260 (hL : w325526) (P : w877358 k F) {n : ℤ} {a b : F} (ha : P.v494659 n a)
    (hb : P.v494659 n b) : P.v494659 n (a - b) := by
  rw [sub_eq_add_neg]
  exact w778331 hL P ha (w621548 hL P hb)

theorem w479887 (hL : w325526) (P : w877358 k F) {n : ℤ} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.v494659 n (f i)) : P.v494659 n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (P.v494659 n) (fun _ _ ha hb => w778331 hL P ha hb) (Or.inl rfl) h

theorem w631337 (hL : w325526) (P : w877358 k F) {t : F} (ht : P.v494659 1 t) :
    1 + t ≠ 0 ∧ P.v121985 (1 + t) = 0 := by
  have h1 : P.v494659 0 (1 : F) := by simpa using w133803 hL P (1 : k)
  have w713276 : 1 + t ≠ 0 := by
    intro h0
    have ht' : t = -1 := by linear_combination h0
    rcases ht with ht | ht
    · rw [ht] at ht'; exact one_ne_zero (neg_eq_zero.mp ht'.symm)
    · rw [ht', show (-1 : F) = algebraMap k F (-1) by simp,
        hL.w041664 k F P (-1) (by simp)] at ht
      omega
  refine ⟨w713276, ?_⟩
  have h0 : P.v494659 0 (1 + t) := w778331 hL P h1 (w826404 P ht (by norm_num))
  rcases h0 with h0 | h0
  · exact absurd h0 w713276
  by_contra hc
  have h2 : P.v494659 1 (1 + t) := Or.inr (by omega)
  have h3 : P.v494659 1 ((1 + t) - t) := w305260 hL P h2 ht
  simp only [add_sub_cancel_right] at h3
  rcases h3 with h3 | h3
  · exact one_ne_zero h3
  · rw [v976526 hL] at h3; omega

theorem v400669 (hL : w325526) (P : w877358 k F) {a : F} (ha : a ≠ 0) (h : P.v121985 a = 0) :
    a⁻¹ ∈ P.R := by
  rw [v674953 hL]
  right
  rw [w926864 hL P ha, h]
  simp

theorem w682435 (hL : w325526) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) (c : k) :
    z ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, v511322] at hz; omega
  · rw [hL.w041664 k F P c hc] at hz; omega

theorem w083082 (hL : w325526) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1)
    (E : Derivation k F F) (hE : E z = 1) : ∀ f ∈ P.R, E f ∈ P.R := by
  have h := (hL.w078483 k F P z (E.restrictScalars ℤ) 0 hz (by intro c; simp)).1
  intro f hf
  have := h.mpr (by simp [hE]) f hf
  simpa using this

theorem w180333 (hL : w325526) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1)
    (E : Derivation k F F) (hE : E z = 1) {g : F} (hg : P.v494659 2 g) : P.v494659 1 (E g) := by
  by_cases hg0 : g = 0
  · left; simp [hg0]
  have w333658 : z ≠ 0 := by rintro rfl; rw [v511322] at hz; omega
  set h := g / z ^ 2 with hh
  have hgh : g = z ^ 2 * h := by rw [hh]; field_simp
  have w767044 : h ∈ P.R := by
    rw [v674953 hL]
    right
    rcases hg with hg | hg
    · exact absurd hg hg0
    rw [hh, div_eq_mul_inv, hL.w633397 k F P _ _ hg0 (inv_ne_zero (pow_ne_zero _ w333658)),
      w926864 hL P (pow_ne_zero _ w333658), v182947 hL P w333658, hz]
    push_cast
    omega
  have w515585 : E h ∈ P.R := w083082 hL P hz E hE h w767044
  have w222105 : P.v494659 1 z := Or.inr (le_of_eq hz.symm)
  have w365541 : E g = z * (algebraMap k F 2 * h + z * E h) := by
    rw [hgh, E.leibniz, E.leibniz_pow, hE]
    simp only [smul_eq_mul, map_ofNat]
    ring
  rw [w365541]
  have h1 : P.v494659 0 (algebraMap k F 2 * h + z * E h) := by
    refine w778331 hL P (w290216 hL P 2 ((v674953 hL P h).mp w767044)) ?_
    simpa using w058150 hL P (w826404 P w222105 (by norm_num)) ((v674953 hL P _).mp w515585)
  simpa using w058150 hL P w222105 h1

end Ord

section Lift

variable {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F w687479] [Algebra K₀ K] [Algebra w687479 K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F w687479 K]

theorem w562553 : Algebra.IsAlgebraic F w687479 := by
  constructor
  intro x
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top F

theorem v361618 (hS : w123865) (w653367 : w285463.w199692 F K₀)
    (hadj : IntermediateField.adjoin w687479 (Set.range (algebraMap K₀ K)) = ⊤) (y : K) :
    y ∈ Submodule.span w687479 (Set.range (algebraMap K₀ K)) := by
  have : Algebra.IsAlgebraic F w687479 := w562553
  have hP := (hS.w012388 F K₀ w687479 K w653367 inferInstance hadj).1
  refine hP.out.inductionOn y ?_ ?_ ?_
  · intro m
    have : (IsScalarTower.toAlgHom F w687479 K).toLinearMap m = m • (algebraMap K₀ K 1) := by
      simp [Algebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · intro s n hn
    rw [Algebra.smul_def]
    induction hn using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact Submodule.subset_span ⟨s * t, by simp⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
  · intro a b ha hb
    exact Submodule.add_mem _ ha hb

theorem w718779 (W : ValuationSubring K₀) (hW : ∀ c : F, algebraMap F K₀ c ∈ W)
    (w713276 : W ≠ ⊤) : ∃ P : w877358 w687479 K, P.R.comap (algebraMap K₀ K) = W := by
  have : Algebra.IsAlgebraic F w687479 := w562553
  set A := LocalSubring.map (algebraMap K₀ K) W.toLocalSubring with hA
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring A
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have w915905 : ∀ a ∈ W, algebraMap K₀ K a ∈ A.toSubring := by
    intro a ha
    rw [hA, LocalSubring.map_toSubring]
    exact Subring.mem_map.mpr ⟨a, ha, rfl⟩
  have w102701 : ∀ a ∈ W, algebraMap K₀ K a ∈ B := fun a ha => hle (w915905 a ha)
  have hcomap : B.comap (algebraMap K₀ K) = W := by
    ext a
    rw [ValuationSubring.mem_comap]
    refine ⟨fun ha => ?_, fun ha => w102701 a ha⟩
    by_contra w437021
    have ha0 : a ≠ 0 := by rintro rfl; exact w437021 W.zero_mem
    have hinv : a⁻¹ ∈ W := (W.mem_or_inv_mem a).resolve_left w437021
    have hu : IsUnit (Subring.inclusion hle ⟨_, w915905 _ hinv⟩) := by
      refine IsUnit.of_mul_eq_one ⟨algebraMap K₀ K a, ha⟩ ?_
      apply Subtype.ext
      simp [Subring.inclusion, map_inv₀, ha0]
    have := hloc
    obtain ⟨v, w573381⟩ := (isUnit_of_map_unit (Subring.inclusion hle) _ hu).exists_right_inv
    have hv1 := congrArg Subtype.val w573381
    simp only [Subring.coe_mul, Subring.coe_one, map_inv₀] at hv1
    have hv' : (v : K) = algebraMap K₀ K a :=
      ((inv_mul_eq_one₀ (by simpa using ha0)).mp hv1).symm
    have w057364 : (v : K) ∈ Subring.map (algebraMap K₀ K) W.toLocalSubring.toSubring := by
      have h2 := v.2
      simp only [hA, LocalSubring.map_toSubring] at h2
      exact h2
    obtain ⟨x, hx, hxv⟩ := Subring.mem_map.mp w057364
    rw [hv'] at hxv
    have hxa : x = a := (algebraMap K₀ K).injective hxv
    subst hxa
    exact w437021 hx
  have hF : ∀ c : F, algebraMap F K c ∈ B := fun c => by
    rw [IsScalarTower.algebraMap_apply F K₀ K]; exact w102701 _ (hW c)
  have hQ : ∀ c : w687479, algebraMap w687479 K c ∈ B := by
    intro c
    obtain ⟨p, w527694, hp⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) c).isIntegral
    let g : F →+* B := (algebraMap F K).codRestrict B hF
    have hint : IsIntegral B (algebraMap w687479 K c) := by
      refine ⟨p.map g, w527694.map g, ?_⟩
      rw [Polynomial.eval₂_map]
      have hg : (algebraMap B K).comp g = (algebraMap w687479 K).comp (algebraMap F w687479) := by
        ext x
        simp [g, ← IsScalarTower.algebraMap_apply]
      rw [hg, ← Polynomial.hom_eval₂, hp, map_zero]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hy]
    exact y.2
  refine ⟨{ R := B, w329091 := hQ, ne_top := fun h => w713276 ?_ }, hcomap⟩
  rw [← hcomap, h]
  ext
  simp [ValuationSubring.mem_comap]

end Lift

section w860025

variable {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F w687479] [Algebra K₀ K] [Algebra w687479 K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F w687479 K]

theorem v616541 [Algebra.IsPushout F K₀ w687479 K] (P : w877358 w687479 K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) (y : K)
    (hy : ∀ Q : w877358 w687479 K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R)
    (L : IntermediateField F w687479) [FiniteDimensional F L] {n : ℕ}
    (b : Module.Basis (Fin n) F L) (k' : Fin n → K₀)
    (hrep : y = ∑ i, algebraMap w687479 K (b i : w687479) * algebraMap K₀ K (k' i)) :
    ∀ i, algebraMap K₀ K (k' i) ∈ P.R := by
  classical
  have : Algebra.IsAlgebraic F w687479 := w562553
  have : IsAlgClosure F w687479 := IsAlgClosure.mk inferInstance inferInstance
  have : Normal F w687479 := IsAlgClosure.normal F w687479
  have : Algebra.IsSeparable F L := Algebra.IsSeparable.of_integral F L
  let ψ : (L →ₐ[F] w687479) → (K →ₐ[F] K) := fun τ =>
    Algebra.pushoutDesc K (IsScalarTower.toAlgHom F K₀ K)
      ((IsScalarTower.toAlgHom F w687479 K).comp (τ.liftNormal w687479)) (fun _ _ => mul_comm _ _)
  have w837078 : ∀ τ a, ψ τ (algebraMap K₀ K a) = algebraMap K₀ K a := fun τ a => by
    simp [ψ, Algebra.pushoutDesc_left]
  have w216979 : ∀ τ (c : w687479),
      ψ τ (algebraMap w687479 K c) = algebraMap w687479 K (τ.liftNormal w687479 c) := by
    intro τ c
    simp [ψ, Algebra.pushoutDesc_right]
  have w183767 : ∀ τ (c : L), ψ τ (algebraMap w687479 K (c : w687479)) = algebraMap w687479 K (τ c) := by
    intro τ c
    rw [w216979]
    congr 1
    have := τ.liftNormal_commutes w687479 c
    simpa using this
  have hmem : ∀ τ, ψ τ y ∈ P.R := by
    intro τ
    have hcomp : ((ψ τ : K →+* K)).comp (algebraMap K₀ K) = algebraMap K₀ K := by
      ext a; exact w837078 τ a
    let Q : w877358 w687479 K :=
      { R := P.R.comap (ψ τ : K →+* K)
        w329091 := fun c => by
          rw [ValuationSubring.mem_comap]
          have := w216979 τ c
          simp only [RingHom.coe_coe] at this ⊢
          rw [this]
          exact P.w329091 _
        ne_top := fun h => hW (by
          have h2 := congrArg (fun V => ValuationSubring.comap V (algebraMap K₀ K)) h
          simp only [ValuationSubring.comap_comap, hcomp] at h2
          rw [h2]
          ext
          simp [ValuationSubring.mem_comap]) }
    have hQ : Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) := by
      simp only [Q, ValuationSubring.comap_comap, hcomp]
    exact hy Q hQ
  have hψ : ∀ τ, ψ τ y = ∑ i, algebraMap w687479 K (τ (b i)) * algebraMap K₀ K (k' i) := by
    intro τ
    rw [hrep, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, w183767, w837078]
  have hcard : Fintype.card (L →ₐ[F] w687479) = n := by
    rw [AlgHom.card F L w687479, Module.finrank_eq_card_basis b, Fintype.card_fin]
  let e : Fin n ≃ (L →ₐ[F] w687479) := (Fintype.equivFinOfCardEq hcard).symm
  let M := Algebra.embeddingsMatrixReindex F w687479 (⇑b) e
  have w557112 : IsUnit M.det := by
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F w687479 (⇑b) e
    have hd := Algebra.discr_not_zero_of_basis F b
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact hd ((map_eq_zero_iff _ (algebraMap F w687479).injective).mp h)
  let f := algebraMap w687479 K
  let v : Fin n → K := fun i => algebraMap K₀ K (k' i)
  have w573381 : Matrix.vecMul v (M.map f) = fun j => ψ (e j) y := by
    funext j
    rw [hψ]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, M, v, f,
      Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hinv : M.map f * (M⁻¹).map f = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M w557112,
      Matrix.map_one f (map_zero f) (map_one f)]
  have w291978 : v = Matrix.vecMul (Matrix.vecMul v (M.map f)) ((M⁻¹).map f) := by
    rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  intro i
  change v i ∈ P.R
  rw [w291978, w573381]
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  exact sum_mem fun j _ => mul_mem (hmem (e j)) (P.w329091 _)

theorem v153612 [Algebra.IsPushout F K₀ w687479 K] (P : w877358 w687479 K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) (y : K)
    (hs : y ∈ Submodule.span w687479 (Set.range (algebraMap K₀ K)))
    (hy : ∀ Q : w877358 w687479 K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R) :
    ∃ (n : ℕ) (β : Fin n → w687479) (k' : Fin n → K₀), (∀ i, algebraMap K₀ K (k' i) ∈ P.R) ∧
      y = ∑ i, algebraMap w687479 K (β i) * algebraMap K₀ K (k' i) := by
  classical
  have : Algebra.IsAlgebraic F w687479 := w562553
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  let L := IntermediateField.adjoin F (c.frange : Set w687479)
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have w916902 : ∀ j, c j ∈ L := by
    intro j
    by_cases h0 : c j = 0
    · rw [h0]; exact L.zero_mem
    · exact IntermediateField.subset_adjoin F _ (Finsupp.mem_frange.mpr ⟨h0, j, rfl⟩)
  let b := Module.finBasis F L
  let r : K₀ → Fin (Module.finrank F L) → F := fun j => b.repr ⟨c j, w916902 j⟩
  let k' : Fin (Module.finrank F L) → K₀ :=
    fun i => ∑ j ∈ c.support, algebraMap F K₀ (r j i) * j
  have hcj : ∀ j, c j = ∑ i, r j i • (b i : w687479) := by
    intro j
    have := congrArg (fun x : L => (x : w687479)) (b.sum_repr ⟨c j, w916902 j⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
    exact this.symm
  have hrep : y = ∑ i, algebraMap w687479 K (b i : w687479) * algebraMap K₀ K (k' i) := by
    rw [← hc, Finsupp.sum]
    simp only [k', map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, hcj j, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F w687479 K,
      IsScalarTower.algebraMap_apply F K₀ K]
    ring
  exact ⟨_, fun i => (b i : w687479), k', v616541 P hW y hy L b k' hrep, hrep⟩

variable [w030724 w687479 K]

theorem w343662 (hL : w325526) (X : Frame w687479 K)
    (hx : X.x ∈ Set.range (algebraMap K₀ K)) (P : w877358 w687479 K) :
    ∃ Q : w877358 w687479 K, Q.R.comap (algebraMap K₀ K) ≠ P.R.comap (algebraMap K₀ K) := by
  obtain ⟨x₀, hx₀⟩ := hx
  have hnc : ∀ c : w687479, X.x ≠ algebraMap w687479 K c := by
    intro c hc
    have := X.hD
    rw [hc, X.D.map_algebraMap] at this
    exact zero_ne_one this
  obtain ⟨g₀, w579582, w280086⟩ : ∃ g₀ : K₀, algebraMap K₀ K g₀ ∈ P.R ∧
      ∀ c : w687479, algebraMap K₀ K g₀ ≠ algebraMap w687479 K c := by
    by_cases hxP : X.x ∈ P.R
    · exact ⟨x₀, by rw [hx₀]; exact hxP, by rw [hx₀]; exact hnc⟩
    · refine ⟨x₀⁻¹, ?_, ?_⟩
      · rw [map_inv₀, hx₀]; exact (P.R.mem_or_inv_mem X.x).resolve_left hxP
      · intro c hc
        rw [map_inv₀, hx₀] at hc
        apply hnc c⁻¹
        rw [map_inv₀, ← hc, inv_inv]
  have hno : ¬ ∀ Q : w877358 w687479 K, Q.v494659 0 (algebraMap K₀ K g₀) := by
    intro h
    obtain ⟨c, hc⟩ := hL.w596665 w687479 K _ h
    exact w280086 c hc
  push Not at hno
  obtain ⟨Q, hQ⟩ := hno
  refine ⟨Q, fun h => hQ ?_⟩
  rw [← v674953 hL]
  have hg : g₀ ∈ P.R.comap (algebraMap K₀ K) := w579582
  rw [← h] at hg
  exact hg

theorem v066753 [Algebra.IsPushout F K₀ w687479 K] (hL : w325526)
    (w477261 : ∀ y : K, y ∈ Submodule.span w687479 (Set.range (algebraMap K₀ K)))
    (X : Frame w687479 K) (hx : X.x ∈ Set.range (algebraMap K₀ K)) (P : w877358 w687479 K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) {z : K} (hz : P.v121985 z = 1)
    (E : Derivation w687479 K K) (hE : E z = 1) :
    ∃ z₁ : K₀, algebraMap K₀ K z₁ ∈ P.R ∧ E (algebraMap K₀ K z₁) ≠ 0 ∧
      P.v121985 (E (algebraMap K₀ K z₁)) = 0 := by
  classical
  obtain ⟨Q₀, w686030⟩ := w343662 hL X hx P
  have hQP : Q₀ ∉ ({P} : Finset (w877358 w687479 K)) := by
    rw [Finset.mem_singleton]; rintro rfl; exact w686030 rfl
  obtain ⟨y, w883883, w879846⟩ := hL.w803016 w687479 K {P} Q₀ (fun _ => z) (fun _ => 2) hQP
  have hyz : P.v494659 2 (y - z) := w883883 P (Finset.mem_singleton_self P)
  have w484762 : z ∈ P.R := by rw [v674953 hL]; right; rw [hz]; norm_num
  have hy : ∀ Q : w877358 w687479 K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R := by
    intro Q hQ
    by_cases w877342 : Q = P
    · rw [w877342]
      have w315725 : y = z + (y - z) := by ring
      rw [w315725]
      exact add_mem w484762 ((v674953 hL _ _).mpr (w826404 P hyz (by norm_num)))
    · rw [v674953 hL]
      refine w879846 Q (by simpa using w877342) ?_
      rintro rfl
      exact w686030 hQ
  obtain ⟨n, β, k', hk', hrep⟩ := v153612 (F := F) P hW y (w477261 y) hy
  have w554858 : E y = 1 + E (y - z) := by rw [map_sub, hE]; ring
  obtain ⟨w713276, w472461⟩ := w631337 hL P (w180333 hL P hz E hE hyz)
  rw [← w554858] at w713276 w472461
  by_contra hcon
  push Not at hcon
  have w264725 : ∀ i, P.v494659 1 (E (algebraMap K₀ K (k' i))) := by
    intro i
    have h0 : P.v494659 0 (E (algebraMap K₀ K (k' i))) :=
      (v674953 hL _ _).mp (w083082 hL P hz E hE _ (hk' i))
    rcases h0 with h0 | h0
    · exact Or.inl h0
    · by_cases w333658 : E (algebraMap K₀ K (k' i)) = 0
      · exact Or.inl w333658
      · right
        have := hcon (k' i) (hk' i) w333658
        omega
  have w112245 : P.v494659 1 (E y) := by
    rw [hrep, map_sum]
    refine w479887 hL P _ _ fun i _ => ?_
    rw [E.leibniz, E.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    exact w290216 hL P _ (w264725 i)
  rcases w112245 with h | h
  · exact w713276 h
  · omega

theorem v044035 (hL : w325526) (hS : w123865) (w653367 : w285463.w199692 F K₀)
    (X : Frame w687479 K) (d : Derivation F K₀ K₀)
    (hadj : IntermediateField.adjoin w687479 (Set.range (algebraMap K₀ K)) = ⊤)
    (hx : X.x ∈ Set.range (algebraMap K₀ K))
    (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a)) (w : ℕ) (φ : K₀) :
    w799124 d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0 := by
  classical
  have : Algebra.IsAlgebraic F w687479 := w562553
  have hP := (hS.w012388 F K₀ w687479 K w653367 inferInstance hadj).1
  have w477261 := v361618 hS w653367 hadj
  have w836787 : algebraMap K₀ K φ ∈ X.R w 0 ↔ ∀ P : w877358 w687479 K, ∀ z : K, P.v121985 z = 1 →
      P.v494659 ((w : ℤ) * P.v121985 (X.D z)) (algebraMap K₀ K φ) := by
    rw [Frame.R, hL.w335429 w687479 K]
    constructor
    · intro h P z hz
      have := h P
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hL.w381394 w687479 K X P z hz] at this
      simpa using this
    · intro h P
      obtain ⟨z, hz⟩ := hL.w477299 w687479 K P
      have := h P z hz
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hL.w381394 w687479 K X P z hz]
      simpa using this
  rw [w836787]
  have w169809 : ∀ (P : w877358 w687479 K) (z : K), P.v121985 z = 1 → ∃ E : Derivation w687479 K K,
      E z = 1 ∧ (∀ f, X.D f = X.D z * E f) ∧ X.D z ≠ 0 := by
    intro P z hz
    obtain ⟨E, hE⟩ := hL.w348956 w687479 K z (w682435 hL P hz)
    have h1 := hL.w302471 w687479 K E X.D z hE
    have hDE : ∀ f, X.D f = X.D z * E f := fun f => by
      have := DFunLike.congr_fun h1 f
      simpa using this
    refine ⟨E, hE, hDE, fun h0 => ?_⟩
    have h2 := X.hD
    rw [hDE, h0, zero_mul] at h2
    exact zero_ne_one h2
  constructor
  · intro hreg P z hz
    obtain ⟨E, hE, hDE, hDz⟩ := w169809 P z hz
    obtain ⟨z₁, hz₁, c, hc, hφ⟩ := hreg (P.R.comap (algebraMap K₀ K)) (fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply F w687479 K]
      exact P.w329091 _)
    rw [ValuationSubring.mem_comap] at hz₁ hc
    have w365541 : algebraMap K₀ K φ =
        X.D z ^ w * (algebraMap K₀ K c * E (algebraMap K₀ K z₁) ^ w) := by
      rw [hφ, map_mul, map_pow, ← hD, hDE]; ring
    rw [w365541]
    have h2 : P.v494659 0 (algebraMap K₀ K c * E (algebraMap K₀ K z₁) ^ w) :=
      (v674953 hL _ _).mp (mul_mem hc (P.R.pow_mem (w083082 hL P hz E hE _ hz₁) _))
    have h1 : P.v494659 ((w : ℤ) * P.v121985 (X.D z)) (X.D z ^ w) := Or.inr (by rw [v182947 hL P hDz])
    simpa using w058150 hL P h1 h2
  · intro h W hW
    by_cases w448513 : W = ⊤
    · obtain ⟨x₀, hx₀⟩ := hx
      have w110546 : d x₀ = 1 := by
        apply (algebraMap K₀ K).injective
        rw [← hD, hx₀, X.hD, map_one]
      refine ⟨x₀, by rw [w448513]; exact ValuationSubring.mem_top _, φ,
        by rw [w448513]; exact ValuationSubring.mem_top _, by rw [w110546]; simp⟩
    obtain ⟨P, w755951⟩ := w718779 (K := K) W hW w448513
    obtain ⟨z, hz⟩ := hL.w477299 w687479 K P
    obtain ⟨E, hE, hDE, hDz⟩ := w169809 P z hz
    obtain ⟨z₁, hz₁, w076856, w672451⟩ :=
      v066753 (F := F) hL w477261 X hx P (by rw [w755951]; exact w448513) hz E hE
    have w441784 : algebraMap K₀ K (d z₁) = X.D z * E (algebraMap K₀ K z₁) := by rw [← hD, hDE]
    have w714891 : d z₁ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at w441784
      exact mul_ne_zero hDz w076856 w441784.symm
    refine ⟨z₁, by rw [← w755951]; exact hz₁, φ / d z₁ ^ w, ?_,
      (div_mul_cancel₀ φ (pow_ne_zero w w714891)).symm⟩
    have h1 : algebraMap K₀ K φ / X.D z ^ w ∈ P.R := by
      rw [v674953 hL]
      by_cases w018247 : algebraMap K₀ K φ = 0
      · left; rw [w018247, zero_div]
      rcases h P z hz with h0 | h0
      · exact absurd h0 w018247
      right
      rw [div_eq_mul_inv, hL.w633397 w687479 K P _ _ w018247 (inv_ne_zero (pow_ne_zero _ hDz)),
        w926864 hL P (pow_ne_zero _ hDz), v182947 hL P hDz]
      linarith
    have h2 : (E (algebraMap K₀ K z₁))⁻¹ ^ w ∈ P.R := P.R.pow_mem (v400669 hL P w076856 w672451) _
    have h3 : algebraMap K₀ K (φ / d z₁ ^ w) =
        (algebraMap K₀ K φ / X.D z ^ w) * (E (algebraMap K₀ K z₁))⁻¹ ^ w := by
      rw [map_div₀, map_pow, w441784, mul_pow, inv_pow, div_mul_eq_div_div, div_eq_mul_inv _ (_ ^ w)]
    rw [← w755951, ValuationSubring.mem_comap, h3]
    exact mul_mem h1 h2

end w860025

end w165256

theorem w165256 : w983494 := by
  intro hL hS F K₀ _ _ _ _ w653367 K _ _ _ _ _ _ _ _ X d hadj hx hD w φ
  exact w165256.v044035 hL hS w653367 X d hadj hx hD w φ

end w439130.w893729.Scheme
