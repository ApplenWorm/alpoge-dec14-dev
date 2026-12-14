module
public import P.M94832

@[expose] public section

namespace w439130.v262029.v131027

namespace w425734

open w387988 w351061 IsDedekindDomain NumberField WeierstrassCurve Matrix
open scoped Classical

section w930170

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem w298424 : w698702 v (1 : K) = 0 := by
  simp [w698702]

theorem w241310 {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : w698702 v (a * b) = w698702 v a + w698702 v b := by
  rw [w698702, w698702, w698702, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha)
    ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem w158571 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    w698702 v (∏ i ∈ s, f i) = ∑ i ∈ s, w698702 v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [w298424]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      w241310 v (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem w154726 {x : K} (hx : v.valuation K x = 1) (n : ℕ) :
    w698702 v (x ^ n) = 0 := by
  simp [w698702, map_pow, hx]

end w930170

theorem w069520 {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    [IsGalois F K] (w : HeightOneSpectrum (𝓞 F)) :
    ∃ (w' : HeightOneSpectrum (𝓞 K)) (e : ℕ), e ∣ Module.finrank F K ∧
      ∀ x : F, w698702 w' (algebraMap F K x) = e * w698702 w x := by
  obtain ⟨⟨P, hPp, hPl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 K)))
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot P
  let w' : HeightOneSpectrum (𝓞 K) := ⟨P, hPp, hP0⟩
  have : w'.asIdeal.LiesOver w.asIdeal := hPl
  refine ⟨w', w.asIdeal.ramificationIdx' w'.asIdeal, ?_, fun x => ?_⟩
  · let : MulSemiringAction Gal(K/F) (𝓞 K) := IsIntegralClosure.MulSemiringAction (𝓞 F) F K (𝓞 K)
    have := IsGaloisGroup.of_isFractionRing Gal(K/F) (𝓞 F) (𝓞 K) F K
    have w428092 : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) w.asIdeal ≠ ⊥ := by
      rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
      exact w.ne_bot
    rw [Ideal.ramificationIdx'_eq_ramificationIdx' _ _ w428092,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal w'.asIdeal Gal(K/F),
      ← IsGalois.card_aut_eq_finrank,
      ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn w.asIdeal (𝓞 K) Gal(K/F)]
    exact (dvd_mul_right _ _).mul_left _
  · rw [w698702, w698702, ← HeightOneSpectrum.valuation_liesOver K w w' x, WithZero.log_pow]
    simp

section Action

variable {F : Type} [Field F]

theorem w659062 (W : WeierstrassCurve F) (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : w316265 W) : w465311 W (σ * τ) T = w465311 W σ (w465311 W τ T) := by
  simp only [w465311]
  rw [Affine.Point.map_map]
  rfl

theorem w150913 (W : WeierstrassCurve F) (T : w316265 W) : w465311 W 1 T = T := by
  cases T <;> rfl

theorem w342968 {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve F}
    (e : (Fin 2 → ZMod p) →+ w316265 W) (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have : p • a = 0 := by ext i; simp
  rw [this, map_zero]

theorem w419322 (w003307 : w735220) {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : w158996 W p) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hσ : ∀ T : w316265 W, p • T = 0 → w465311 W (σ ^ p) T = T) :
    ∀ T : w316265 W, p • T = 0 → w465311 W σ T = T := by
  obtain ⟨e, J, ⟨hinj, hsurj⟩, w513829, hact⟩ := hN
  have hex : ∀ a, ∃ b, e b = w465311 W σ (e a) := fun a => by
    obtain ⟨b, hb⟩ := hsurj (w465311 W σ (e a))
      (by rw [← map_nsmul, w342968, map_zero])
    exact ⟨b, hb⟩
  choose φ hφ using hex
  have w081924 : ∀ a b, φ (a + b) = φ a + φ b := fun a b =>
    hinj (by rw [hφ, map_add, map_add, map_add, hφ, hφ])
  let w856600 := (AddMonoidHom.mk' φ w081924).toZModLinearMap p
  let g : Matrix (Fin 2) (Fin 2) (ZMod p) := (LinearMap.toMatrix' w856600)ᵀ
  have hg : ∀ a, a ᵥ* g = φ a := fun a => by
    simp only [g, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl
  have w619250 : ∀ M N : Matrix (Fin 2) (Fin 2) (ZMod p), (∀ a, a ᵥ* M = a ᵥ* N) → M = N := by
    intro M N h
    have : Mᵀ = Nᵀ := Matrix.toLin'.injective (LinearMap.ext fun a => by
      simp only [Matrix.toLin'_apply, ← Matrix.vecMul_transpose, Matrix.transpose_transpose, h])
    simpa using congrArg Matrix.transpose this
  obtain ⟨s, hs⟩ := hact σ
  have hcomm : g * J = J * g ∨ g * J = -(J * g) := by
    have key : ∀ a, a ᵥ* (J * g) = (s : ℤ) • (a ᵥ* (g * J)) := fun a => by
      apply hinj
      rw [← Matrix.vecMul_vecMul, hg, hφ, hs a (φ a) (hφ a).symm, ← Matrix.vecMul_vecMul, hg,
        map_zsmul]
    rcases Int.units_eq_one_or s with rfl | rfl
    · left; exact (w619250 _ _ fun a => by simpa using key a).symm
    · right
      have : J * g = -(g * J) := w619250 _ _ fun a => by simpa [Matrix.vecMul_neg] using key a
      rw [this, neg_neg]
  have w453135 : ∀ k a, e (φ^[k] a) = w465311 W (σ ^ k) (e a) ∧ a ᵥ* g ^ k = φ^[k] a := by
    intro k
    induction k with
    | zero => intro a; simp [w150913]
    | succ k ih =>
      intro a
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', hφ, (ih a).1, ← w659062, ← pow_succ']
      · rw [pow_succ, ← Matrix.vecMul_vecMul, (ih a).2, hg, Function.iterate_succ_apply']
  have hgp : g ^ p = 1 := w619250 _ _ fun a => by
    rw [(w453135 p a).2, Matrix.vecMul_one]
    exact hinj (by rw [(w453135 p a).1, hσ _ (w342968 e a)])
  have hg1 := w003307 p hp2 J g w513829 hcomm hgp
  intro T hT
  obtain ⟨a, rfl⟩ := hsurj T hT
  rw [← hφ, ← hg, hg1, Matrix.vecMul_one]

theorem w729069 (w003307 : w735220) {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : w158996 W p) (L : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F L] [IsGalois F L]
    (hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ ∈ L.fixingSubgroup ↔ ∀ T : w316265 W, p • T = 0 → w465311 W σ T = T) :
    ¬ p ∣ Module.finrank F L := by
  intro hdvd
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card p hdvd
  let σ := τ.liftNormal (AlgebraicClosure F)
  have w507174 : ∀ x : L, σ (x : AlgebraicClosure F) = ((τ x : L) : AlgebraicClosure F) :=
    fun x => AlgEquiv.liftNormal_commutes τ (AlgebraicClosure F) x
  have w462571 : ∀ k (x : L), (σ ^ k) (x : AlgebraicClosure F) = ((τ ^ k) x : AlgebraicClosure F) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, AlgEquiv.mul_apply, w507174, ih, pow_succ, AlgEquiv.mul_apply]
  have w205544 : σ ^ p ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [w462571 p ⟨x, hx⟩, ← hτ, pow_orderOf_eq_one]
    rfl
  have hσ : σ ∈ L.fixingSubgroup := (hfix σ).2 (w419322 w003307 hp2 hN σ ((hfix _).1 w205544))
  have hτ1 : τ = 1 := AlgEquiv.ext fun x => Subtype.ext <| by
    rw [← w507174]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x x.2
  rw [hτ1, orderOf_one] at hτ
  exact (Fact.out : p.Prime).one_lt.ne hτ

end Action

section Transfer

variable {F K M : Type} [Field F] [Field K] [Field M] [Algebra F K] [Algebra F M] [Algebra K M]
  [IsScalarTower F K M] (W : WeierstrassCurve F)

theorem w598324 : (W.baseChange K).map (algebraMap K M) = W.baseChange M :=
  WeierstrassCurve.map_baseChange W (IsScalarTower.toAlgHom F K M)

theorem w278680 (Q : (W.baseChange K).toAffine.Point) :
    (Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F K M) Q).xRep 0 =
      algebraMap K M (Q.xRep 0) := by
  cases Q with
  | zero => exact (map_one (algebraMap K M)).symm
  | some x y h => simp [Affine.Point.map_some]

theorem w850233 (p : ℕ) (P : (W.baseChange K).toAffine.Point) :
    algebraMap K M (w546650 (W.baseChange K) p P) =
      w546650 (W.baseChange M) p
        (Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F K M) P) := by
  have hb₂ : (W.baseChange M).b₂ = algebraMap K M (W.baseChange K).b₂ := by
    rw [← w598324 (K := K), map_b₂]
  have w207071 : (W.baseChange M).b₄ = algebraMap K M (W.baseChange K).b₄ := by
    rw [← w598324 (K := K), map_b₄]
  have w788767 : (W.baseChange M).b₆ = algebraMap K M (W.baseChange K).b₆ := by
    rw [← w598324 (K := K), map_b₆]
  have hΔ : (W.baseChange M).Δ = algebraMap K M (W.baseChange K).Δ := by
    rw [← w598324 (K := K), map_Δ]
  simp only [w546650, w526547, map_div₀, map_pow, map_prod, map_add, map_mul, map_ofNat,
    ← map_nsmul, w278680, hb₂, w207071, w788767, hΔ]

end Transfer

theorem w426557 {F : Type} [Field F] [CharZero F] {W : WeierstrassCurve F} {p : ℕ}
    (L : IntermediateField F (AlgebraicClosure F))
    (hfix : ∀ σ ∈ L.fixingSubgroup, ∀ T : w316265 W, p • T = 0 → w465311 W σ T = T)
    (T : w316265 W) (hT : p • T = 0) : ∃ P : (W.baseChange L).toAffine.Point,
      Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F L (AlgebraicClosure F)) P = T := by
  cases T with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have hmem : ∀ z, (∀ σ ∈ L.fixingSubgroup, σ z = z) → z ∈ L := fun z hz => by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
      exact hz
    have hxy : ∀ σ ∈ L.fixingSubgroup, σ x = x ∧ σ y = y := fun σ hσ => by
      have := hfix σ hσ _ hT
      simp only [w465311, Affine.Point.map_some, Affine.Point.some.injEq] at this
      exact this
    let x' : L := ⟨x, hmem x fun σ hσ => (hxy σ hσ).1⟩
    let y' : L := ⟨y, hmem y fun σ hσ => (hxy σ hσ).2⟩
    have hns : (W.baseChange L).toAffine.Nonsingular x' y' :=
      (W.toAffine.baseChange_nonsingular (IsScalarTower.toAlgHom F L (AlgebraicClosure F)).injective
        x' y').mp h
    exact ⟨.some x' y' hns, rfl⟩

end w425734

open w387988 w351061 IsDedekindDomain NumberField WeierstrassCurve w425734
open scoped Classical

theorem w925674 : w425734 := by
  intro w646408 w703352 w736504 w003307 F _ _ W p hΔ hp w796932 hN w hwp hj
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨e, he, w728137⟩ := w703352 F W p hΔ hp3
  obtain ⟨L, _, _, hfix⟩ := w736504 F W p hΔ hp3
  have : NumberField L := NumberField.of_module_finite F L
  have w392499 := w729069 w003307 (by omega) hN L hfix
  obtain ⟨w', E, hE, w472461⟩ := w069520 (K := L) w
  have w076856 : E ≠ 0 := by
    rintro rfl
    exact Module.finrank_pos.ne' (zero_dvd_iff.1 hE)
  have w772245 : ¬ p ∣ E := fun h => w392499 (h.trans hE)
  choose P hP using fun v : Fin 2 → ZMod p =>
    w426557 L (fun σ hσ => (hfix σ).1 hσ) (e v) (w342968 e v)
  have w701094 : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero _).2 hΔ
  have w005394 : w420111 (W.baseChange L) = algebraMap F L (w420111 W) := by
    simp only [w420111, WeierstrassCurve.baseChange, map_c₄, map_Δ, map_div₀, map_pow]
  have w823267 : ∀ v, v ≠ 0 → addOrderOf (P v) = p := by
    intro v w573381
    rw [← addOrderOf_injective _ (Affine.Point.map_injective
      (W' := W) (IsScalarTower.toAlgHom F L (AlgebraicClosure F))) (P v), hP v]
    refine addOrderOf_eq_prime (w342968 e v) fun h0 => w573381 (he.1 ?_)
    rw [h0, map_zero]
  set S := Finset.univ.erase (0 : Fin 2 → ZMod p) with w677583
  have hr0 : ∀ v ∈ S, w546650 (W.baseChange L) p (P v) ≠ 0 := fun v w573381 =>
    (w646408 L (W.baseChange L) p (P v) w701094 hp hp3
      (by convert w823267 v (Finset.ne_of_mem_erase w573381))).1
  have w902899 : algebraMap F L ((p : F) ^ (12 * (p - 1))) *
      ∏ v ∈ S, w546650 (W.baseChange L) p (P v) = 1 := by
    apply (algebraMap L (AlgebraicClosure F)).injective
    rw [map_mul, map_prod, map_one, ← IsScalarTower.algebraMap_apply, map_pow, map_natCast, ← w728137]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [w850233 W p (P v), ← hP v]
    congr!
  have hsum : ∑ v ∈ S, w698702 w' (w546650 (W.baseChange L) p (P v)) = 0 := by
    have h := congrArg (w698702 w') w902899
    rw [w241310 _ ((map_ne_zero _).2 (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)))
      (Finset.prod_ne_zero_iff.2 hr0), w158571 _ _ _ hr0, w472461,
      w154726 w hwp, mul_zero, zero_add, w298424] at h
    exact h
  have w300601 : w698702 w' (w420111 (W.baseChange L)) = E * w698702 w (w420111 W) := by rw [w005394, w472461]
  have hneg : E * w698702 w (w420111 W) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast Nat.pos_of_ne_zero w076856) hj
  by_contra w658346
  have w264725 : ∀ v ∈ S, w698702 w' (w546650 (W.baseChange L) p (P v)) ≤
      ((p : ℤ) - 1) * (E * w698702 w (w420111 W)) := by
    intro v w573381
    have hloc := ((w646408 L (W.baseChange L) p (P v) w701094 hp hp3
      (by convert w823267 v (Finset.ne_of_mem_erase w573381))).2 w').2 (by rw [w300601]; exact hneg)
    rw [w300601] at hloc
    rcases hloc with h | h
    · exact h
    · exfalso
      apply w658346
      have hdvd : (p : ℤ) ∣ ((p : ℤ) - 1) * ((E : ℤ) * w698702 w (w420111 W)) :=
        ⟨-w698702 w' (w546650 (W.baseChange L) p (P v)), by linarith⟩
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpr.dvd_or_dvd hdvd with h1 | h1
      · have h2 : (p : ℤ) ∣ 1 := by simpa using dvd_sub (dvd_refl (p : ℤ)) h1
        have := Int.eq_one_of_dvd_one (by positivity) h2
        omega
      · rcases hpr.dvd_or_dvd h1 with h2 | h2
        · exact absurd (Int.natCast_dvd_natCast.mp h2) w772245
        · exact h2
  have hle := Finset.sum_le_sum w264725
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hle
  have hS : (0 : ℤ) < S.card := by
    have : Pi.single 0 1 ∈ S := by simp [w677583]
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by
    have : (20 : ℤ) ≤ p := by exact_mod_cast w796932
    linarith
  nlinarith [mul_neg_of_pos_of_neg hp1 hneg]

end w439130.v262029.v131027
