import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M53115

noncomputable section

namespace w439130.w705092.Cone

open MvPolynomial Module w439130.V w439130.V.w618655 w374723
open MvPolynomial Module w439130.V w439130.V.w618655 w374723

namespace w613908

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


theorem w717605 (h : (⊤ : IntermediateField ℚ K).FG) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hS]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem w349475 {L R σ : Type} [Field L] [CommRing R] [Algebra R K] [Algebra R L]
    [Subsingleton (R →+* L)] (ι : K →+* L) (τ : σ → K) (H : MvPolynomial σ R) :
    ι (aeval τ H) = aeval (ι ∘ τ) H := by
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom]
  exact MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl

theorem w986582 {L : Type} [Field L] [CharZero L] {n : ℕ} (ι : K →+* L)
    (τ : Fin n → K) (x : K) (hx : IsIntegral (ring (ι ∘ τ)) (ι x)) :
    IsIntegral (ring τ) x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : ring τ →+* L := ι.comp (algebraMap (ring τ) K)
  have hlift : p.map (algebraMap (ring (ι ∘ τ)) L) ∈ Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map]
    have hc : ((p.coeff k : L)) ∈ (ring τ).map ι.toRatAlgHom := by
      have h1 : (p.coeff k : L) ∈ Algebra.adjoin ℚ (Set.range (ι ∘ τ)) := (p.coeff k).2
      have h2 : Set.range (ι ∘ τ) = ι.toRatAlgHom '' Set.range τ := by
        rw [Set.range_comp]; rfl
      rwa [h2, Algebra.adjoin_image] at h1
    obtain ⟨y, hy, hyx⟩ := hc
    exact ⟨⟨y, hy⟩, by simpa [f] using hyx⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (hp.map _)
  refine ⟨q, hqm, ι.injective ?_⟩
  rw [map_zero, Polynomial.hom_eval₂]
  change Polynomial.eval₂ f (ι x) q = 0
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
  exact hpx

theorem w775209 {σ : Type} (O : ValuationSubring K) (τ : σ → K) (hτ : ∀ i, τ i ∈ O)
    (H : MvPolynomial σ ℤ) : aeval τ H ∈ O := by
  rw [aeval_def]
  exact MvPolynomial.eval₂_mem (fun i _ => by simpa using intCast_mem O (H.coeff i)) hτ

theorem w925634 (O : ValuationSubring K) (x : K) :
    O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  constructor
  · intro h
    have hx : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨hx, (O.valuation_le_one_iff _).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨hx, h1, h2⟩
    exact w841299 O.valuation ((O.valuation_le_one_iff _).2 h1) ((O.valuation_le_one_iff _).2 h2) hx

theorem transfer {L : Type} [Field L] [CharZero L] (ι : K →+* L) (O : ValuationSubring K)
    (O' : ValuationSubring L) (h : ∀ x, ι x ∈ O' ↔ x ∈ O) (x : K) :
    (O'.valuation (ι x) ≤ 1 ↔ O.valuation x ≤ 1) ∧ (O'.valuation (ι x) = 1 ↔ O.valuation x = 1) ∧
    (O'.valuation (ι x) < 1 ↔ O.valuation x < 1) := by
  have h1 : O'.valuation (ι x) ≤ 1 ↔ O.valuation x ≤ 1 := by
    rw [O'.valuation_le_one_iff, O.valuation_le_one_iff, h]
  have h2 : O'.valuation (ι x) = 1 ↔ O.valuation x = 1 := by
    rw [w925634, w925634, ← map_inv₀, h, h, map_ne_zero]
  refine ⟨h1, h2, ?_⟩
  simp only [lt_iff_le_and_ne, ne_eq, h1, h2]

theorem w856681 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

theorem w968506 {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨P, hP, hb, h0⟩ := hx
  exact ⟨P, hP, (w951798 _ Empty g g' P P).1 h hb, h0⟩

theorem w462990 {n : ℕ} {z : Fin n → K} {g g' : ℕ} (h : g ≤ g') (hz : w678714 g z) :
    w678714 g' z := by
  obtain ⟨h1, h2, k, hk, w, hw, hg⟩ := hz
  exact ⟨h1, h2.trans h, k, hk.trans h, w, fun l => w968506 h (hw l), hg⟩

theorem w402103 {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (τ : Fin n → K)
    (l : Fin n) (hτ : ∀ k, k ≠ l → τ k ∈ O) (hl : 1 ≤ O.valuation (τ l))
    (P : MvPolynomial (Fin n) ℤ) :
    O.valuation (aeval τ P) ≤ O.valuation (τ l) ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]
    simp
  have h2 : ∏ i ∈ d.support, O.valuation (τ i ^ d i) ≤
      O.valuation (τ l) ^ P.totalDegree := by
    calc ∏ i ∈ d.support, O.valuation (τ i ^ d i)
        ≤ ∏ i ∈ d.support, O.valuation (τ l) ^ d i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          apply pow_le_pow_left'
          by_cases hi : i = l
          · rw [hi]
          · exact ((O.valuation_le_one_iff _).2 (hτ i hi)).trans hl
      _ = O.valuation (τ l) ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ hl (le_totalDegree hd)
  calc _ ≤ 1 * O.valuation (τ l) ^ P.totalDegree := mul_le_mul' h1 h2
    _ = _ := one_mul _

end w613908

theorem w613908 : w792010 := by
  intro w758293 hML hDL G G' w922230 w080602 w482950 w144644 s n P hP
  obtain ⟨hBs, w726112, hms, hCs⟩ := hP
  have hG : w767388 G := w922230.1
  obtain ⟨C0, w819175⟩ := P.nonempty
  have w970213 : C0 ∈ P.log := P.sub w819175
  obtain ⟨w768333, w120801, w773442, w340735⟩ := (w482950 s n C0.Y (hCs C0 w970213).1).1
  have hns : n ≤ G s := hBs.2.1.trans (hG.v269580 s).le
  obtain ⟨Hc, w534096, w529800, -, w278718⟩ := w144644 (G s) n hns
  have w571516 : v074912.w353828 G := w080602.1
  have w630299 : ∀ C ∈ P.log, (∀ i, w854558 (G s) C.Y.τ (C.t i)) ∧
      w854558 (G s) C.Y.τ (C.a)⁻¹ := by
    intro C hC
    obtain ⟨w502759, htF, haS⟩ := hCs C hC
    let E : w198150 := w198150.mk (K := C.Y.K) (τ := Fin n) C.Y.τ w502759.1
    exact ⟨fun i => _root_.w439130.w705092.Cone.w613908.w968506
      (hG.v269580 s).le (htF.2 i), (w571516 E s C.a C.a haS haS).2.2.2.1⟩
  have w843856 : ∀ C ∈ P.log, ∀ O : ValuationSubring C.Y.K, (∀ l, C.Y.τ l ∈ O) →
      ∀ x, w854558 (G s) C.Y.τ x → O.valuation (aeval C.Y.τ Hc * x) ≤ 1 := by
    intro C _ O hO x hx
    have := w278718 C.Y O x hx 1 le_rfl (fun l => (O.valuation_le_one_iff _).2 (hO l))
    rwa [one_pow] at this
  have w859767 : C0.a ≠ 0 := P.ne C0 w970213
  have w357405 : ∀ C : w289150 P.B, ∀ {R : Type} [CommRing R] [Algebra R P.B.K] [Algebra R C.Y.K]
      [Subsingleton (R →+* C.Y.K)] (c : MvPolynomial (Fin n) R),
      C.ι (aeval P.B.τ c) = aeval C.Y.τ c := by
    intro C R _ _ _ _ c
    rw [_root_.w439130.w705092.Cone.w613908.w349475, C.map]
  have hint : ∀ f, P.w869807 1 f →
      IsIntegral (ring P.B.τ) (aeval P.B.τ (Hc * w768333) ^ (P.m + 1) * f) := by
    intro f hf
    simp only [v894449.w869807, mul_one, pow_one] at hf
    by_contra hρ
    have w694965 : ¬ IsIntegral (ring C0.Y.τ) (C0.ι (aeval P.B.τ (Hc * w768333) ^ (P.m + 1) * f)) := by
      intro h
      apply hρ
      refine _root_.w439130.w705092.Cone.w613908.w986582 C0.ι P.B.τ _ ?_
      rwa [C0.map]
    have w703352 := _root_.w439130.w705092.Cone.w613908.w896019
      C0.Y.basis
    obtain ⟨q, v, R, B, e, hq, w447984, w008990, hR, hB, -, w500740, hunit⟩ :=
      w758293 C0.Y.K ⊥ (_root_.w439130.w705092.Cone.w613908.w717605 C0.Y.fg) n
        C0.Y.τ w703352 _ (fun h => w694965 (_root_.w439130.w705092.Cone.w613908.w756892
          _ _ (fun x hx =>
            _root_.w439130.w705092.Cone.w613908.w783739 hx) h))
    obtain ⟨q', rfl⟩ := _root_.w439130.w705092.Cone.w613908.w089139 q
    have hq' : Prime q' := (MulEquiv.prime_iff (MvPolynomial.mapEquiv (Fin n)
      (_root_.w439130.w705092.Cone.w613908.v208527 (K := C0.Y.K)))).1 hq
    set O := v.valuationSubring with w838685
    have hE := v.isEquiv_valuation_valuationSubring
    have hmem : ∀ x, x ∈ O ↔ v x ≤ 1 := fun x => v.mem_valuationSubring_iff x
    have w666257 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
      w500740 x ((hB x).2 (_root_.w439130.w705092.Cone.w613908.w924115 R hx))
    have w242362 : ∀ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ C0.Y.K),
        aeval C0.Y.τ c ∈ R :=
      fun c => (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
    have w653517 : ∀ c : MvPolynomial (Fin n) ℚ, v (aeval C0.Y.τ c) ≤ 1 := fun c => by
      rw [← _root_.w439130.w705092.Cone.w613908.w853923]
      exact w666257 _ (w242362 _)
    have w075282 : ∀ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ C0.Y.K),
        ¬ MvPolynomial.mapEquiv (Fin n)
          (_root_.w439130.w705092.Cone.w613908.v208527 (K := C0.Y.K)) q' ∣ c →
        v (aeval C0.Y.τ c) = 1 := by
      intro c hc
      have w713276 : aeval C0.Y.τ c ≠ 0 := by
        intro h0
        apply hc
        rw [algebraicIndependent_iff.1 w703352.1 c h0]
        exact dvd_zero _
      have hinv : (aeval C0.Y.τ c)⁻¹ ∈ R :=
        (hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ w713276]⟩
      exact _root_.w439130.w705092.Cone.w613908.w841299 v
        (w666257 _ (w242362 c)) (w666257 _ hinv) w713276
    have w273137 : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c → v (aeval C0.Y.τ c) = 1 := by
      intro c hc
      rw [← _root_.w439130.w705092.Cone.w613908.w853923]
      exact w075282 _ (by rwa [map_dvd_iff])
    have hcont : w032380 O C0.Y.τ := by
      refine ⟨fun r => (hmem _).2 ?_, fun j => (hmem _).2 ?_⟩
      · have h : (r : C0.Y.K) = aeval C0.Y.τ (MvPolynomial.C r) := by
          rw [aeval_C]
          exact (eq_ratCast (algebraMap ℚ C0.Y.K) r).symm
        rw [h]
        exact w653517 _
      · have h : C0.Y.τ j = aeval C0.Y.τ (MvPolynomial.X j : MvPolynomial (Fin n) ℚ) :=
          (aeval_X _ _).symm
        rw [h]
        exact w653517 _
    have w731177 : O.valuation (aeval C0.Y.τ q') < 1 := by
      rw [_root_.w439130.w705092.Cone.w613908.w853923] at w008990
      exact hE.lt_one_iff_lt_one.1 w008990
    have w373463 : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c → O.valuation (aeval C0.Y.τ c) = 1 :=
      fun c hc => hE.eq_one_iff_eq_one.1 (w273137 c hc)
    have w873977 : C0.ι (aeval P.B.τ (Hc * w768333) ^ (P.m + 1) * f) ∉ O := by
      rw [hmem]
      exact not_le.2 w447984
    apply w873977
    have w106632 : ∀ Y : w523590 n, ∀ H : MvPolynomial (Fin n) ℤ,
        aeval Y.τ H = aeval Y.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) :=
      fun Y H => (MvPolynomial.aeval_map_algebraMap ℚ _ _).symm
    have w399561 : ∀ H : MvPolynomial (Fin n) ℤ, O.valuation (aeval C0.Y.τ H) ≤ 1 := fun H =>
      (O.valuation_le_one_iff _).2
        (_root_.w439130.w705092.Cone.w613908.w775209 O _ hcont.2 H)
    by_cases w006533 : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) (Hc * w768333)
    ·
      set w835098 := O.comap C0.ι with w121756
      have hm0 : ∀ x, C0.ι x ∈ O ↔ x ∈ w835098 := fun x => ValuationSubring.mem_comap.symm
      have w307765 : ∀ r : ℚ, (r : P.B.K) ∈ w835098 := fun r => by
        rw [← hm0, map_ratCast]; exact hcont.1 r
      obtain ⟨C, hC, w130405, w427796, hcomap⟩ := P.cover w835098 w307765
      have w304552 : ∀ x, C.ι x ∈ w130405 ↔ x ∈ w835098 := fun x => by
        rw [← hcomap, ValuationSubring.mem_comap]
      have w112052 := _root_.w439130.w705092.Cone.w613908.transfer C0.ι w835098 O hm0
      have w707494 := _root_.w439130.w705092.Cone.w613908.transfer C.ι w835098 w130405 w304552
      have w066474 : w032380 w130405 C.Y.τ := by
        refine ⟨w427796.1, fun j => ?_⟩
        rw [← congrFun C.map j, Function.comp_apply, w304552, ← hm0]
        rw [← Function.comp_apply (f := C0.ι), C0.map]
        exact hcont.2 j
      have w247761 : w130405.valuation (aeval C.Y.τ q') < 1 := by
        rw [← w357405 C q']
        refine (w707494 _).2.2.2 ((w112052 _).2.2.1 ?_)
        rw [w357405 C0 q']
        exact w731177
      have w088888 : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c →
          w130405.valuation (aeval C.Y.τ c) = 1 := by
        intro c hc
        rw [← w357405 C c]
        refine (w707494 _).2.1.2 ((w112052 _).2.1.1 ?_)
        rw [w357405 C0 c]
        exact w373463 c hc
      obtain ⟨w519932, w203211⟩ := (hDL n C.Y w130405).1 q' hq' w066474 w247761 w088888
      obtain ⟨u, hu⟩ := hf.1 C hC w130405 w519932 w427796
      have w009678 := w843856 C hC w130405 w066474.2 _ (w630299 C hC).2
      have w881341 : w130405.valuation (aeval C.Y.τ q') * w130405.valuation (w927390 C.Y.D u) ≤ 1 := by
        rw [← map_mul]; exact (w130405.valuation_le_one_iff _).2 (w203211 u)
      obtain ⟨r, hr⟩ := w006533
      have hr1 : w130405.valuation (aeval C.Y.τ r) ≤ 1 := by
        rw [w130405.valuation_le_one_iff, aeval_def]
        exact MvPolynomial.eval₂_mem (fun i _ => by simpa using w066474.1 (r.coeff i)) w066474.2
      have hu2 : w130405.valuation (aeval C.Y.τ w768333) ≤ 1 := (w130405.valuation_le_one_iff _).2
        (_root_.w439130.w705092.Cone.w613908.w775209 w130405 _ w066474.2 w768333)
      have w285364 : w130405.valuation (aeval C.Y.τ (Hc * w768333)) ≤ w130405.valuation (aeval C.Y.τ q') := by
        rw [w106632 C.Y, hr, map_mul, map_mul]
        exact mul_le_of_le_one_right' hr1
      have w775492 : C.a ≠ 0 := P.ne C hC
      have hmid : w130405.valuation (aeval C.Y.τ (Hc * w768333)) * w130405.valuation (C.ι f) ≤
          w130405.valuation (aeval C.Y.τ Hc * (C.a)⁻¹) * w130405.valuation (C.a * C.ι f) := by
        rw [← map_mul, ← map_mul]
        have he : aeval C.Y.τ Hc * (C.a)⁻¹ * (C.a * C.ι f) = aeval C.Y.τ Hc * C.ι f := by
          field_simp
        rw [he, map_mul, map_mul, map_mul]
        exact mul_le_mul' (mul_le_of_le_one_right' hu2) le_rfl
      rw [hm0, ← w304552, ← w130405.valuation_le_one_iff, map_mul C.ι, map_pow C.ι, w357405 C (Hc * w768333),
        map_mul w130405.valuation, map_pow w130405.valuation]
      calc w130405.valuation (aeval C.Y.τ (Hc * w768333)) ^ (P.m + 1) * w130405.valuation (C.ι f)
          = w130405.valuation (aeval C.Y.τ (Hc * w768333)) ^ P.m *
            (w130405.valuation (aeval C.Y.τ (Hc * w768333)) * w130405.valuation (C.ι f)) := by
            rw [pow_succ, mul_assoc]
        _ ≤ w130405.valuation (aeval C.Y.τ q') ^ P.m *
            (1 * w130405.valuation (w927390 C.Y.D u) ^ P.m) :=
            mul_le_mul' (pow_le_pow_left' w285364 _) (hmid.trans (mul_le_mul' w009678 hu))
        _ = (w130405.valuation (aeval C.Y.τ q') * w130405.valuation (w927390 C.Y.D u)) ^ P.m := by
            rw [one_mul, mul_pow]
        _ ≤ 1 := pow_le_one' w881341 _
    ·
      have w119855 : O.valuation (aeval C0.Y.τ (Hc * w768333)) = 1 := by
        rw [w106632]; exact w373463 _ w006533
      rw [map_mul, map_mul] at w119855
      have w457534 : O.valuation (aeval C0.Y.τ Hc) = 1 :=
        _root_.w439130.w705092.Cone.w613908.w856681 (w399561 Hc) (w399561 w768333) w119855
      have w505752 : O.valuation (aeval C0.Y.τ w768333) = 1 :=
        _root_.w439130.w705092.Cone.w613908.w856681 (w399561 w768333) (w399561 Hc)
          (by rw [mul_comm]; exact w119855)
      obtain ⟨w157548, -⟩ := (hDL n C0.Y O).1 q' hq' hcont w731177 w373463
      have w846707 : ∀ i, C0.t i ∈ O := by
        intro i
        have := w843856 C0 w970213 O hcont.2 _ ((w630299 C0 w970213).1 i)
        rwa [map_mul, w457534, one_mul, O.valuation_le_one_iff] at this
      have w457028 : O.valuation (C0.a)⁻¹ ≤ 1 := by
        have := w843856 C0 w970213 O hcont.2 _ (w630299 C0 w970213).2
        rwa [map_mul, w457534, one_mul] at this
      obtain ⟨u, hu1, w649543⟩ := hf.2 C0 w819175 O w157548 ⟨hcont.1, w846707⟩
      have w197245 := w340735 O hcont w505752
      have w090622 : ∀ x y, x ∈ O → v y = 1 → x / y ∈ O := fun x y hx hy => by
        rw [hmem, map_div₀, hy, div_one]
        exact (hmem _).1 hx
      have w036682 : ∀ z ∈ B, v z = 1 → ∀ j, C0.Y.D j z / z ∈ O := by
        intro z hz w922698 j
        obtain ⟨c, hc, hint⟩ := _root_.w439130.w705092.Cone.w613908.clear C0.Y.τ _ hq
          R hR z ((hB z).1 hz)
        have hc1 := w075282 c hc
        have w752668 : v (aeval C0.Y.τ c * z) = 1 := by rw [map_mul, hc1, w922698, one_mul]
        have h1 : C0.Y.D j (aeval C0.Y.τ c * z) ∈ O := w197245 _ hint j
        have h2 : C0.Y.D j (aeval C0.Y.τ c) ∈ O :=
          w197245 _ (_root_.w439130.w705092.Cone.w613908.w924115 _
            (_root_.w439130.w705092.Cone.w613908.w713358 C0.Y.τ c)) j
        have w076920 : aeval C0.Y.τ c ≠ 0 := fun h => by simp [h] at hc1
        have w260390 : z ≠ 0 := fun h => by simp [h] at w922698
        have w759487 : C0.Y.D j z / z = C0.Y.D j (aeval C0.Y.τ c * z) / (aeval C0.Y.τ c * z) -
            C0.Y.D j (aeval C0.Y.τ c) / aeval C0.Y.τ c := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          field_simp
          ring
        rw [w759487]
        exact sub_mem (w090622 _ _ h1 w752668) (w090622 _ _ h2 hc1)
      have hentry : ∀ j i, C0.Y.D j (u i) / u i ∈ O := by
        intro j i
        have w826580 : v (u i) = 1 := hE.eq_one_iff_eq_one.2 (hu1 i)
        obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit (u i) w826580
        have w156631 : b ≠ 0 := fun h => by simp [h] at hvb
        have hva : v a = 1 := by rw [← hab, map_mul, w826580, hvb, one_mul]
        have hy : u i = a / b := (eq_div_iff w156631).2 hab
        have w759487 : C0.Y.D j (u i) / u i = C0.Y.D j a / a - C0.Y.D j b / b := by
          have hane : a ≠ 0 := fun h => by simp [h] at hva
          rw [hy, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          field_simp
        rw [w759487]
        exact sub_mem (w036682 a ha hva j) (w036682 b hb hvb j)
      have w980278 : O.valuation (w927390 C0.Y.D u) ≤ 1 :=
        (O.valuation_le_one_iff _).2 (_root_.w439130.w705092.Cone.w613908.w835024 O _
          fun j i => hentry j i)
      rw [← O.valuation_le_one_iff, map_mul C0.ι, map_pow C0.ι, w357405 C0 (Hc * w768333),
        map_mul O.valuation, map_pow O.valuation, map_mul (aeval C0.Y.τ), map_mul O.valuation,
        w457534, w505752, one_mul, one_pow, one_mul]
      have he : C0.ι f = (C0.a)⁻¹ * (C0.a * C0.ι f) := by field_simp
      rw [he, map_mul]
      calc O.valuation (C0.a)⁻¹ * O.valuation (C0.a * C0.ι f)
          ≤ 1 * O.valuation (w927390 C0.Y.D u) ^ P.m := mul_le_mul' w457028 w649543
        _ ≤ 1 := by rw [one_mul]; exact pow_le_one' w980278 _
  have w473606 : ∀ C : w289150 P.B, ∀ k, C.Y.τ k = C.ι (P.B.τ k) := fun C k => (congrFun C.map k).symm
  set E := P.m * (Hc * w768333).totalDegree + w768333.totalDegree + G (G s) with w730890
  have hdc : Hc.totalDegree ≤ G^[2] s := w529800.1
  have hdu : w768333.totalDegree ≤ G^[1] s := w773442.1
  have w702439 : (Hc * w768333).totalDegree ≤ G^[3] s :=
    (totalDegree_mul _ _).trans (hG.v707039 hdc (hG.up hdu (by norm_num)))
  have w078760 : P.m ≤ G^[3] s := hms.trans (hG.w016201 3 s)
  have w303042 : E ≤ G^[6] s :=
    hG.v707039 (hG.v707039 (hG.v904578 w078760 w702439) (hG.up hdu (by norm_num)))
      (hG.up (show G (G s) ≤ G^[2] s from le_rfl) (by norm_num))
  set s' := G^[6] s with hs'
  have hinf : ∀ f, P.w869807 1 f → ∀ l O, w900403 P.B.τ l O →
      aeval P.B.τ (Hc * w768333) ^ (P.m + 1) * f / P.B.τ l ^ s' ∈ O := by
    intro f hf l O hO
    simp only [v894449.w869807, mul_one, pow_one] at hf
    have hQ : ∀ r : ℚ, (r : P.B.K) ∈ O := (hO 0).1.1
    obtain ⟨C, hC, w130405, w427796, hcomap⟩ := P.cover O hQ
    have w304552 : ∀ x, C.ι x ∈ w130405 ↔ x ∈ O := fun x => by
      rw [← hcomap, ValuationSubring.mem_comap]
    have tr := _root_.w439130.w705092.Cone.w613908.transfer C.ι O w130405 w304552
    have hz2 : C.ι ∘ Function.update P.B.τ l (P.B.τ l)⁻¹ =
        Function.update C.Y.τ l (C.Y.τ l)⁻¹ := by
      funext k
      by_cases hk : k = l
      · subst hk; simp [w473606 C]
      · simp [Function.update_of_ne hk, w473606 C]
    have hAI : w900403 C.Y.τ l w130405 := by
      show ∀ h, w424561 h w130405 (Function.update C.Y.τ l (C.Y.τ l)⁻¹) l
      rw [← hz2]
      intro h
      obtain ⟨⟨-, w009678⟩, hlt, w916552⟩ := hO h
      refine ⟨⟨w427796.1, fun j => (w304552 _).2 (w009678 j)⟩, (tr _).2.2.2 hlt, fun c hcb hcd => ?_⟩
      rw [← _root_.w439130.w705092.Cone.w613908.w349475]
      exact (tr _).2.1.2 (w916552 c hcb hcd)
    obtain ⟨w519932, w203211⟩ := (hDL n C.Y w130405).2.1 l hAI
    obtain ⟨u, hu⟩ := hf.1 C hC w130405 w519932 w427796
    have w831488 : w130405.valuation (w927390 C.Y.D u) ≤ 1 := (w130405.valuation_le_one_iff _).2 (w203211 u)
    obtain ⟨⟨-, w333658⟩, w262220, -⟩ := hAI 0
    have w374999 : ∀ k, k ≠ l → C.Y.τ k ∈ w130405 := fun k hk => by
      simpa [Function.update_of_ne hk] using w333658 k
    have w551961 : C.Y.τ l ≠ 0 := C.Y.basis.1.ne_zero l
    have hlt' : w130405.valuation (C.Y.τ l)⁻¹ < 1 := by simpa using w262220
    set T := w130405.valuation (C.Y.τ l) with hT
    have w857782 : 1 ≤ T := le_of_lt ((Valuation.one_lt_val_iff _ w551961).2 hlt')
    have w700477 : ∀ k, w130405.valuation (C.Y.τ k) ≤ T := by
      intro k
      by_cases hk : k = l
      · rw [hk]
      · exact ((w130405.valuation_le_one_iff _).2 (w374999 k hk)).trans w857782
    have w009678 := w278718 C.Y w130405 _ (w630299 C hC).2 T w857782 w700477
    have hH := _root_.w439130.w705092.Cone.w613908.w402103 w130405 C.Y.τ l w374999 w857782
      (Hc * w768333)
    have w209294 := _root_.w439130.w705092.Cone.w613908.w402103 w130405 C.Y.τ l w374999 w857782
      w768333
    have w775492 : C.a ≠ 0 := P.ne C hC
    have w759487 : C.ι (aeval P.B.τ (Hc * w768333) ^ (P.m + 1) * f) =
        aeval C.Y.τ (Hc * w768333) ^ P.m * aeval C.Y.τ w768333 * (aeval C.Y.τ Hc * (C.a)⁻¹) *
          (C.a * C.ι f) := by
      rw [map_mul C.ι, map_pow C.ι, w357405 C (Hc * w768333), map_mul (aeval C.Y.τ)]
      field_simp
      ring
    have w107972 : w130405.valuation (C.ι (aeval P.B.τ (Hc * w768333) ^ (P.m + 1) * f)) ≤ T ^ E := by
      rw [w759487, map_mul, map_mul, map_mul, map_pow]
      calc _ ≤ (T ^ (Hc * w768333).totalDegree) ^ P.m * T ^ w768333.totalDegree * T ^ G (G s) * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (pow_le_pow_left' hH _) w209294) w009678)
              (hu.trans (pow_le_one' w831488 _))
        _ = T ^ E := by
            rw [mul_one, ← pow_mul, ← pow_add, ← pow_add, w730890, Nat.mul_comm P.m]
    rw [← w304552, map_div₀, map_pow, ← w473606 C l, ← w130405.valuation_le_one_iff, map_div₀, map_pow]
    have hpos : 0 < T ^ s' := lt_of_lt_of_le zero_lt_one (one_le_pow₀ w857782)
    exact (div_le_one₀ hpos).2 (w107972.trans (pow_le_pow_right₀ w857782 w303042))
  have w219747 : w678714 s' P.B.τ :=
    _root_.w439130.w705092.Cone.w613908.w462990 (hG.w016201 6 s) hBs
  obtain ⟨N, e, he, w477261⟩ := (w482950 s' n P.B w219747).2.1
  have w567277 : G s' = G^[7] s := (Function.iterate_succ_apply' G 6 s).symm
  have hc0 : aeval P.B.τ (Hc * w768333) ≠ 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap ℚ]
    intro h0
    apply mul_ne_zero w534096 w120801
    have := (injective_iff_map_eq_zero _).1 P.B.basis.1 _ h0
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using this)
  have w954584 : v992012 (G (G s) + G s) (Hc * w768333) :=
    (w951798 (Fin n) Empty _ _ Hc w768333).2.2.2.2.2.2.1 w529800 w773442
  have hHp := (w951798 (Fin n) Empty (G (G s) + G s) 0 (Hc * w768333) (Hc * w768333)).2.2.2.2.2.2.2.1
    w954584 (P.m + 1)
  have w240261 : (P.m + 1) * (G (G s) + G s) ≤ G s' := by
    rw [w567277]
    have h1 : P.m + 1 ≤ G^[1] s := by
      have := hG.v269580 s; simp only [Function.iterate_one]; omega
    refine hG.up (i := 4) (hG.v904578 (hG.up (i := 1) h1 (by norm_num))
      (hG.v707039 (show G (G s) ≤ G^[2] s from le_rfl)
        (hG.up (i := 1) (show G s ≤ G^[1] s from le_rfl) (by norm_num)))) (by norm_num)
  have w536209 : v992012 (G s') ((Hc * w768333) ^ (P.m + 1)) :=
    (w951798 (Fin n) Empty _ _ ((Hc * w768333) ^ (P.m + 1)) ((Hc * w768333) ^ (P.m + 1))).1 w240261 hHp
  obtain ⟨w674330, -⟩ := P.one
  let w465394 : w198150 := w198150.mk (K := P.B.K) (τ := Fin n) P.B.τ hBs.1
  have w925897 : ∀ k, w854558 (G s') P.B.τ (P.B.τ k) := fun k =>
    _root_.w439130.w705092.Cone.w613908.w968506
      (hG.1 (hG.w016201 6 s))
      ((w571516 w465394 s (P.y w674330) (P.y w674330) (w726112.2 w674330) (w726112.2 w674330)).2.2.2.2.1 k)
  have w890316 : v074912.v801307 G := w080602.2.1
  set c := aeval P.B.τ (Hc * w768333) ^ (P.m + 1) with w839225
  have hc' : c ≠ 0 := pow_ne_zero _ hc0
  refine ⟨N, fun i => e i * c⁻¹, ⟨he.1.trans ?_, fun i => ?_⟩, ?_⟩
  · rw [w567277]; exact w922230.le (i := 7) le_rfl (by norm_num)
  · let w : Option (Fin n) → P.B.K := fun o => o.elim (e i) P.B.τ
    have hw : ∀ o, w854558 (G s') w465394.y (w o) := by
      intro o; cases o with
      | none => exact he.2 i
      | some k => exact w925897 k
    have hq : w913216 (G s') w (e i * c⁻¹) := by
      refine ⟨MvPolynomial.X none, rename some ((Hc * w768333) ^ (P.m + 1)), ?_,
        (w951798 (Fin n) (Option (Fin n)) (G s') 0 ((Hc * w768333) ^ (P.m + 1))
          ((Hc * w768333) ^ (P.m + 1))).2.2.2.2.2.2.2.2.2.1 w536209 some, ?_, ?_⟩
      · have h1 := (w951798 (Option (Fin n)) Empty 0 0 0 0).2.2.1 none
        exact (w951798 _ Empty 1 _ (MvPolynomial.X none) (MvPolynomial.X none)).1
          (by have := hG.v269580 s'; omega) h1
      · rw [aeval_rename]; simpa [w, Function.comp_def, w839225] using hc'
      · rw [aeval_rename, MvPolynomial.aeval_X]
        have : aeval (w ∘ some) ((Hc * w768333) ^ (P.m + 1)) = c := by
          simp [w, Function.comp_def, w839225]
        rw [this]; simp [w]; field_simp
    have := (w890316 w465394 (G s') (Option (Fin n))).1 w (e i * c⁻¹) hw hq
    refine _root_.w439130.w705092.Cone.w613908.w968506 ?_ this
    rw [w567277]
    exact w922230.le (i := 8) (show G (G^[7] s) ≤ G^[8] s from
      (Function.iterate_succ_apply' G 7 s).symm.le) (by norm_num)
  · intro f hf
    have hx := w477261 (c * f) (hint f hf) (hinf f hf)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨a, ?_⟩
    have : f = (c * f) * c⁻¹ := by field_simp
    rw [this, ← ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]

end w439130.w705092.Cone
