import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M40294

noncomputable section

namespace w439130.w705092.w374723

open MvPolynomial Module w439130.V w439130.V.w618655
open MvPolynomial Module w439130.V w439130.V.w618655

namespace w726291

variable {K : Type} [Field K] [CharZero K]

def v208527 : ℚ ≃+* (⊥ : IntermediateField ℚ K) :=
  (IntermediateField.botEquiv ℚ K).symm.toRingEquiv

theorem w853923 {σ : Type} (T : σ → K) (c : MvPolynomial σ ℚ) :
    aeval T (MvPolynomial.mapEquiv σ (v208527 (K := K)) c) = aeval T c := by
  rw [MvPolynomial.mapEquiv_apply]
  change eval₂ (algebraMap _ K) T (map _ c) = eval₂ (algebraMap ℚ K) T c
  rw [eval₂_map]
  congr 1

theorem w089139 {σ : Type} (c : MvPolynomial σ (⊥ : IntermediateField ℚ K)) :
    ∃ c' : MvPolynomial σ ℚ, MvPolynomial.mapEquiv σ (v208527 (K := K)) c' = c :=
  ⟨_, RingEquiv.apply_symm_apply _ c⟩

theorem w783739 {S : Set K} {x : K}
    (hx : x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S) : x ∈ Algebra.adjoin ℚ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 r.2
    have h : algebraMap (⊥ : IntermediateField ℚ K) K r = algebraMap ℚ K a := ha.symm
    rw [h]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem w970950 {S : Set K} {x : K} (hx : x ∈ Algebra.adjoin ℚ S) :
    x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ (⊥ : IntermediateField ℚ K) K]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem w713358 {n : ℕ} (T : Fin n → K)
    (c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K)) :
    aeval T c ∈ Algebra.adjoin ℚ (Set.range T) := by
  apply w783739
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨c, rfl⟩

theorem w924115 {R : Type} [CommRing R] [Algebra R K] (A : Subalgebra R K) {x : K}
    (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : A))

def v926054 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) : A₁ →+* A₂ where
  toFun a := ⟨a, h a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem w756892 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsIntegral A₁ x) : IsIntegral A₂ x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (v926054 A₁ A₂ h), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem w531857 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K]
    [Algebra R₂ K] (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsAlgebraic A₁ x) : IsAlgebraic A₂ x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  have hf : Function.Injective (v926054 A₁ A₂ h) := fun a b hab => by
    have h' := congrArg Subtype.val hab
    exact Subtype.ext h'
  refine ⟨p.map (v926054 A₁ A₂ h), (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  exact hpx

theorem w896019 {n : ℕ} {T : Fin n → K} (hT : IsTranscendenceBasis ℚ T) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T := by
  obtain ⟨hind, halg⟩ := isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.1 hT
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨?_, ?_⟩
  · refine algebraicIndependent_iff.2 fun p hp => ?_
    obtain ⟨c, rfl⟩ := w089139 p
    rw [w853923] at hp
    rw [algebraicIndependent_iff.1 hind c hp, map_zero]
  · exact ⟨fun x => w531857 _ _ (fun y hy => w970950 hy)
      (halg.isAlgebraic x)⟩

theorem v812102 {ι : Type} [Fintype ι] (y : ι → K)
    (hy : IntermediateField.adjoin ℚ (Set.range y) = ⊤) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  classical
  refine ⟨Finset.univ.image y, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hy]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem w841299 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {x : K}
    (h1 : v x ≤ 1) (h2 : v x⁻¹ ≤ 1) (hx : x ≠ 0) : v x = 1 := by
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have h : v (x * x⁻¹) < 1 := by
    rw [map_mul]
    calc v x * v x⁻¹ ≤ v x * 1 := mul_le_mul_right h2 _
      _ < 1 := by rwa [mul_one]
  rw [mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ h

theorem w835024 {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

theorem clear {n : ℕ} (T : Fin n → K) (q : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K))
    (hq : Prime q) (R : Subalgebra ℚ K)
    (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K),
      ¬ q ∣ b ∧ x * aeval T b = aeval T a)
    (x : K) (hx : IsIntegral R x) :
    ∃ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K), ¬ q ∣ c ∧
      IsIntegral (Algebra.adjoin ℚ (Set.range T)) (aeval T c * x) := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  choose A w488775 w259668 hAB using fun k => (hR (p.coeff k : K)).1 (p.coeff k).2
  obtain ⟨N, hN⟩ : ∃ N, p.natDegree = N := ⟨_, rfl⟩
  refine ⟨∏ k ∈ Finset.range (N + 1), w488775 k, ?_, ?_⟩
  · rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact w259668 k hk
  set c := ∏ k ∈ Finset.range (N + 1), w488775 k with w839225
  have hcR : aeval T c ∈ R := (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
  set s : R := ⟨aeval T c, hcR⟩
  have w432456 := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap R K) (s := s) hpx
  have w295639 : ((p.scaleRoots s).map (algebraMap R K)).Monic :=
    ((Polynomial.monic_scaleRoots_iff s).2 hp).map _
  have hlift : (p.scaleRoots s).map (algebraMap R K) ∈
      Polynomial.lifts (algebraMap (Algebra.adjoin ℚ (Set.range T)) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, map_mul, map_pow, hN]
    suffices h : (p.coeff k : K) * aeval T c ^ (N - k) ∈ Algebra.adjoin ℚ (Set.range T) from
      ⟨⟨_, h⟩, rfl⟩
    rcases lt_trichotomy k N with hk | hk | hk
    · have hsplit : (p.coeff k : K) * aeval T c =
          aeval T (A k * ∏ j ∈ (Finset.range (N + 1)).erase k, w488775 j) := by
        have hc : c = w488775 k * ∏ j ∈ (Finset.range (N + 1)).erase k, w488775 j :=
          (Finset.mul_prod_erase _ _ (Finset.mem_range.2 (by omega))).symm
        rw [hc, map_mul, ← mul_assoc, hAB k, map_mul]
      obtain ⟨e, he⟩ : ∃ e, N - k = e + 1 := ⟨N - k - 1, by omega⟩
      rw [he, pow_succ', ← mul_assoc, hsplit]
      exact mul_mem (w713358 T _) (pow_mem (w713358 T c) e)
    · rw [hk, Nat.sub_self, pow_zero, mul_one, ← hN, hp.coeff_natDegree]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  obtain ⟨Q, hQ, -, w544475⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift w295639
  refine ⟨Q, w544475, ?_⟩
  rw [← Polynomial.eval_map, hQ, Polynomial.eval_map]
  exact w432456

end w726291

theorem w726291 : w831906 := by
  intro w758293 hPL G w844436 g d X w977455
  obtain ⟨H, w152520, w954584, w107961⟩ := w844436 g d X w977455
  refine ⟨H, w152520, w954584, fun m f hf => ?_⟩
  by_contra hρ
  have w703352 := _root_.w439130.w705092.w374723.w726291.w896019 X.basis
  obtain ⟨q, v, R, B, e, hq, w447984, w008990, hR, hB, -, w500740, hunit⟩ :=
    w758293 X.K ⊥ (_root_.w439130.w705092.w374723.w726291.v812102 X.y X.top) X.n X.τ w703352 _
      (fun h => hρ (_root_.w439130.w705092.w374723.w726291.w756892 _ _
        (fun x hx =>
          _root_.w439130.w705092.w374723.w726291.w783739 hx) h))
  obtain ⟨q', rfl⟩ := _root_.w439130.w705092.w374723.w726291.w089139 q
  have hq' : Prime q' := (MulEquiv.prime_iff (MvPolynomial.mapEquiv (Fin X.n)
    (_root_.w439130.w705092.w374723.w726291.v208527 (K := X.K)))).1 hq
  set O := v.valuationSubring with w838685
  have hE := v.isEquiv_valuation_valuationSubring
  have hmem : ∀ x, x ∈ O ↔ v x ≤ 1 := fun x => v.mem_valuationSubring_iff x
  have w666257 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
    w500740 x ((hB x).2 (_root_.w439130.w705092.w374723.w726291.w924115 R hx))
  have w242362 : ∀ c : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K), aeval X.τ c ∈ R :=
    fun c => (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
  have w653517 : ∀ c : MvPolynomial (Fin X.n) ℚ, v (aeval X.τ c) ≤ 1 := fun c => by
    rw [← _root_.w439130.w705092.w374723.w726291.w853923]
    exact w666257 _ (w242362 _)
  have w075282 : ∀ c : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
      ¬ MvPolynomial.mapEquiv (Fin X.n)
        (_root_.w439130.w705092.w374723.w726291.v208527 (K := X.K)) q' ∣ c →
      v (aeval X.τ c) = 1 := by
    intro c hc
    have w713276 : aeval X.τ c ≠ 0 := by
      intro h0
      apply hc
      rw [algebraicIndependent_iff.1 w703352.1 c h0]
      exact dvd_zero _
    have hinv : (aeval X.τ c)⁻¹ ∈ R := (hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ w713276]⟩
    exact _root_.w439130.w705092.w374723.w726291.w841299 v
      (w666257 _ (w242362 c)) (w666257 _ hinv) w713276
  have w273137 : ∀ c : MvPolynomial (Fin X.n) ℚ, ¬ q' ∣ c → v (aeval X.τ c) = 1 := by
    intro c hc
    rw [← _root_.w439130.w705092.w374723.w726291.w853923]
    exact w075282 _ (by rwa [map_dvd_iff])
  have hcont : w032380 O X.τ := by
    refine ⟨fun r => (hmem _).2 ?_, fun j => (hmem _).2 ?_⟩
    · have h : (r : X.K) = aeval X.τ (MvPolynomial.C r) := by
        rw [aeval_C]
        exact (eq_ratCast (algebraMap ℚ X.K) r).symm
      rw [h]
      exact w653517 _
    · have h : X.τ j = aeval X.τ (MvPolynomial.X j : MvPolynomial (Fin X.n) ℚ) :=
        (aeval_X _ _).symm
      rw [h]
      exact w653517 _
  have w731177 : O.valuation (aeval X.τ q') < 1 := by
    rw [_root_.w439130.w705092.w374723.w726291.w853923] at w008990
    exact hE.lt_one_iff_lt_one.1 w008990
  obtain ⟨w157548, w463900⟩ := (hPL d X O).1 q' hq' hcont w731177
    (fun c hc => hE.eq_one_iff_eq_one.1 (w273137 c hc))
  obtain ⟨u, hu, w649543⟩ := hf O w157548
  have hfv : v f ≤ v (w927390 X.D u) ^ m := by
    rw [← map_pow]
    refine hE.le_iff_le.2 ?_
    rw [map_pow]
    exact w649543
  have w106632 : aeval X.τ H = aeval X.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) :=
    (MvPolynomial.aeval_map_algebraMap ℚ _ _).symm
  refine absurd w447984 (not_lt.2 ?_)
  by_cases w006533 : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) H
  · obtain ⟨r, hr⟩ := w006533
    have w285364 : v (aeval X.τ H) ≤ v (aeval X.τ q') := by
      rw [w106632, hr, map_mul, map_mul]
      exact mul_le_of_le_one_right' (w653517 r)
    have hL : v (aeval X.τ q' * w927390 X.D u) ≤ 1 := (hmem _).1 (w463900 u)
    calc v (aeval X.τ H ^ m * f) = v (aeval X.τ H) ^ m * v f := by rw [map_mul, map_pow]
      _ ≤ v (aeval X.τ q') ^ m * v (w927390 X.D u) ^ m :=
          mul_le_mul' (pow_le_pow_left' w285364 m) hfv
      _ = v (aeval X.τ q' * w927390 X.D u) ^ m := by rw [map_mul,   mul_pow]
      _ ≤ 1 := pow_le_one' hL m
  · have w119855 : v (aeval X.τ H) = 1 := by
      rw [w106632]
      exact w273137 _ w006533
    obtain ⟨w926297, w197245⟩ := w107961 O hcont (hE.eq_one_iff_eq_one.1 w119855)
    have w090622 : ∀ x y, x ∈ O → v y = 1 → x / y ∈ O := fun x y hx hy => by
      rw [hmem, map_div₀, hy, div_one]
      exact (hmem _).1 hx
    have w036682 : ∀ z ∈ B, v z = 1 → ∀ j, X.D j z / z ∈ O := by
      intro z hz w922698 j
      obtain ⟨c, hc, hint⟩ :=
        _root_.w439130.w705092.w374723.w726291.clear X.τ _ hq R hR z ((hB z).1 hz)
      have hc1 := w075282 c hc
      have w752668 : v (aeval X.τ c * z) = 1 := by rw [map_mul, hc1, w922698, one_mul]
      have h1 : X.D j (aeval X.τ c * z) ∈ O := w197245 _ hint j
      have h2 : X.D j (aeval X.τ c) ∈ O :=
        w197245 _ (_root_.w439130.w705092.w374723.w726291.w924115 _
          (_root_.w439130.w705092.w374723.w726291.w713358 X.τ c)) j
      have w076920 : aeval X.τ c ≠ 0 := fun h => by simp [h] at hc1
      have w260390 : z ≠ 0 := fun h => by simp [h] at w922698
      have w759487 : X.D j z / z =
          X.D j (aeval X.τ c * z) / (aeval X.τ c * z) - X.D j (aeval X.τ c) / aeval X.τ c := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        field_simp
        ring
      rw [w759487]
      exact sub_mem (w090622 _ _ h1 w752668) (w090622 _ _ h2 hc1)
    have hentry : ∀ j i, X.D j (u i) / u i ∈ O := by
      intro j i
      have hu1 : v (u i) = 1 := hE.eq_one_iff_eq_one.2 (hu w926297 i)
      obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit (u i) hu1
      have w156631 : b ≠ 0 := fun h => by simp [h] at hvb
      have hva : v a = 1 := by rw [← hab, map_mul, hu1, hvb, one_mul]
      have hane : a ≠ 0 := fun h => by simp [h] at hva
      have hy : u i = a / b := (eq_div_iff w156631).2 hab
      have w759487 : X.D j (u i) / u i = X.D j a / a - X.D j b / b := by
        rw [hy, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        field_simp
      rw [w759487]
      exact sub_mem (w036682 a ha hva j) (w036682 b hb hvb j)
    have w980278 : v (w927390 X.D u) ≤ 1 :=
      (hmem _).1 (_root_.w439130.w705092.w374723.w726291.w835024 O _
        fun j i => hentry j i)
    calc v (aeval X.τ H ^ m * f) = v f := by rw [map_mul, map_pow, w119855, one_pow, one_mul]
      _ ≤ v (w927390 X.D u) ^ m := hfv
      _ ≤ 1 := pow_le_one' w980278 m

end w439130.w705092.w374723
