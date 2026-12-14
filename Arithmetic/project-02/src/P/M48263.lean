import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M02834

noncomputable section

namespace w439130.w705092.Cone

open MvPolynomial Module w439130.V w439130.V.w618655 w374723
open MvPolynomial Module w439130.V w439130.V.w618655 w374723

namespace w560041

theorem w251261 {K L : Type} [Field K] [Field L] (φ : K →+* L) (O : ValuationSubring L)
    (x y : K) : (O.comap φ).valuation x ≤ (O.comap φ).valuation y ↔
      O.valuation (φ x) ≤ O.valuation (φ y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨φ a, ValuationSubring.mem_comap.1 a.2⟩, by simp [← ha]⟩
  · rintro ⟨b, hb⟩
    by_cases hy : y = 0
    · subst hy
      have h0 : φ x = 0 := by rw [← hb]; simp
      have hx : x = 0 := (map_eq_zero φ).1 h0
      exact ⟨0, by simp [hx]⟩
    · have w162481 : φ y ≠ 0 := (map_ne_zero φ).2 hy
      have hxy : φ (x / y) = b := by rw [map_div₀, ← hb, mul_div_cancel_right₀ _ w162481]
      refine ⟨⟨x / y, ValuationSubring.mem_comap.2 (hxy ▸ b.2)⟩, ?_⟩
      exact div_mul_cancel₀ x hy

theorem v511997 {K : Type} [Field K] (O : ValuationSubring K) {x : K} (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) (hx : x ≠ 0) : O.valuation x = 1 := by
  have hu : IsUnit (⟨x, h1⟩ : O) :=
    IsUnit.of_mul_eq_one (⟨x⁻¹, h2⟩ : O) (Subtype.ext (by simp [hx]))
  simpa using (ValuationSubring.valuation_eq_one_iff O ⟨x, h1⟩).1 hu

theorem v713420 {L L' : Type} [CommRing L] [CommRing L'] (φ : L →+* L') {N : ℕ}
    (y : Fin N → L) (p : MvPolynomial (Fin N) ℤ) : aeval (φ ∘ y) p = φ (aeval y p) := by
  have h := MvPolynomial.comp_aeval_apply y φ.toIntAlgHom p
  simpa [Function.comp_def] using h.symm

theorem w713358 {K : Type} [Field K] (O : ValuationSubring K) {N : ℕ}
    (p : MvPolynomial (Fin N) ℤ) {y : Fin N → K} (hy : ∀ i, y i ∈ O) : aeval y p ∈ O := by
  have h := v713420 O.toSubring.subtype (fun i => (⟨y i, hy i⟩ : O.toSubring)) p
  have h2 : (O.toSubring.subtype ∘ fun i => (⟨y i, hy i⟩ : O.toSubring)) = y := rfl
  rw [h2] at h
  rw [h]
  exact (aeval (fun i => (⟨y i, hy i⟩ : O.toSubring)) p).2

theorem w429633 (Q : System) {L : Type} [Field L] (μ ν : L) (y : Fin Q.N → L) :
    Q.v563462 μ (Q.v563462 ν y) = Q.v563462 (μ * ν) y := by
  funext p
  simp only [System.v563462, mul_zpow]
  ring

theorem w724801 (Q : System) {K L : Type} [Field K] [Field L] (φ : K →+* L) (μ : K)
    (y : Fin Q.N → K) : φ ∘ Q.v563462 μ y = Q.v563462 (φ μ) (φ ∘ y) := by
  funext p
  simp [System.v563462, map_zpow₀]

theorem w955736 (Q : System) {L : Type} [Field L] (y : Fin Q.N → L) :
    Q.v563462 (1 : L) y = y := by
  funext p
  simp [System.v563462]

theorem w115674 (w335322 : w110070) {Q : System} (w080602 : Q.v602443) {n : ℕ} {X : w523590 n}
    (R : v977017 X) {x : Fin Q.N → X.K} (w167635 : Q.w884527 x) (w749051 : Q.v149832 x)
    (O : ValuationSubring R.Ω) (hQ : ∀ q : ℚ, (q : R.Ω) ∈ O) {a : X.K} (ha : a ≠ 0)
    (hw : O.valuation (R.u * algebraMap X.K R.Ω a) = 1) {z : Fin Q.r × (Fin Q.N → X.K)}
    (hz : z ∈ Q.w382262 x) (hint : ∀ p, algebraMap X.K R.Ω (Q.v563462 a⁻¹ z.2 p) ∈ O) {l : Fin Q.q}
    (hδ : O.valuation (algebraMap X.K R.Ω (aeval (Q.v563462 a⁻¹ z.2) (Q.δ z.1 l))) = 1) :
    Q.w767388 (Q.v439092 R x) O := by
  set ρ := algebraMap X.K R.Ω with hρ
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  have hμ : ρ a⁻¹ ≠ 0 := by simp [ha]
  obtain ⟨w180136, -, h3⟩ := w335322 Q X.K R.Ω ρ x (ρ a⁻¹) w080602 w167635 hμ
  obtain ⟨-, w791458, -⟩ := h3 w749051
  have heq1 : Q.v563462 (ρ a⁻¹) (ρ ∘ z.2) = ρ ∘ Q.v563462 a⁻¹ z.2 := (w724801 Q ρ a⁻¹ z.2).symm
  have w922698 : (z.1, ρ ∘ Q.v563462 a⁻¹ z.2) ∈ Q.w382262 (Q.v563462 (ρ a⁻¹) (ρ ∘ x)) := by
    rw [w791458, ← heq1]
    exact ⟨z, hz, rfl⟩
  have w537358 : O.valuation (Q.W : R.Ω) = 1 := by
    have w547309 : (Q.W : R.Ω) ≠ 0 := by exact_mod_cast w080602.weights.1.ne'
    apply v511997 O _ _ w547309
    · exact_mod_cast hQ (Q.W : ℚ)
    · simpa using hQ ((Q.W : ℚ)⁻¹)
  obtain ⟨-, hunit⟩ := w080602.unit R.Ω _ O w180136 w537358 _ w922698 (fun p => hint p)
    ⟨l, by simpa [v713420] using hδ⟩
  obtain ⟨l', hl'⟩ := hunit _ hw
  obtain ⟨-, -, w977972⟩ := w335322 Q X.K R.Ω ρ x R.u w080602 w167635 hu0
  obtain ⟨-, w362114, -⟩ := w977972 w749051
  have w890153 : Q.v563462 (R.u * ρ a) (ρ ∘ Q.v563462 a⁻¹ z.2) = Q.v563462 R.u (ρ ∘ z.2) := by
    rw [← heq1, w429633, mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
  refine ⟨(z.1, Q.v563462 R.u (ρ ∘ z.2)), ?_, ?_, l', ?_⟩
  · show _ ∈ Q.w382262 (Q.v563462 R.u (ρ ∘ x))
    rw [w362114]
    exact ⟨z, hz, rfl⟩
  · intro p
    show Q.v563462 R.u (ρ ∘ z.2) p ∈ O
    rw [← w890153, ← ValuationSubring.valuation_le_one_iff]
    simp only [System.v563462]
    rw [map_mul, map_zpow₀, hw, one_zpow, one_mul, ValuationSubring.valuation_le_one_iff]
    exact hint p
  · show O.valuation (aeval (Q.v563462 R.u (ρ ∘ z.2)) (Q.δ z.1 l')) = 1
    rw [← w890153]
    exact hl'

theorem w751685 {Q : System} {n : ℕ} {X : w523590 n} (R : v977017 X) (x : Fin Q.N → X.K) {a : X.K}
    (ha : a ≠ 0) (S : Set X.K) (hS : ∀ p, Q.v563462 a⁻¹ x p ∈ S) : ∀ y ∈ gen (Q.v439092 R x),
      y ∈ Subfield.closure (insert (R.u * algebraMap X.K R.Ω a) (algebraMap X.K R.Ω '' S)) := by
  intro y hy
  rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hy
  refine (Subfield.closure_le.2 ?_) hy
  have ha' : algebraMap X.K R.Ω a ≠ 0 := by simpa using ha
  rintro _ (⟨q, rfl⟩ | ⟨p, rfl⟩)
  · rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  · set T := insert (R.u * algebraMap X.K R.Ω a) (algebraMap X.K R.Ω '' S) with hT
    have hmem := Subfield.mul_mem (Subfield.closure T)
      (Subfield.zpow_mem (Subfield.closure T)
        (Subfield.subset_closure (Set.mem_insert _ _)) (Q.wt p))
      (Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (hS p))))
    rw [SetLike.mem_coe]
    convert hmem using 1
    simp only [System.v439092, System.v563462, Function.comp_apply, map_mul, map_zpow₀, map_inv₀,
      mul_zpow, inv_zpow]
    field_simp

end w560041

theorem w560041 : w383278 := by
  intro w419093 w383172 w214339 w760459 w960237 w308541 w335322 w740395 Q n c j X x w080602 w092569 w298248
  obtain ⟨R⟩ := w383172 n X
  have w285604 := w298248
  obtain ⟨w167635, w749051, -, ⟨p₀, w042023, w299240⟩, -⟩ := w285604
  set ρ := algebraMap X.K R.Ω with hρ
  set J := j * Q.v538031 c with w513829
  set M := j * Q.v538031 c + (n + 5) * Q.E + 1 with hM
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  obtain ⟨w547309, w664215, hdisc⟩ := w080602.weights
  obtain ⟨f, w276893, w029106, w439759⟩ := w740395 Q n c j (n + 5) X R x w080602 w092569 w298248
  obtain ⟨w391261, w141207, w300559⟩ := w335322 Q X.K R.Ω ρ x R.u w080602 w167635 hu0
  obtain ⟨-, -, w946438⟩ := w300559 w749051
  have hcone : Q.v439092 R x = Q.v563462 R.u (ρ ∘ x) := rfl
  have w238426 : Q.pow x p₀ = 1 := by simp [System.pow, w042023, w299240]
  set g := R.u ^ (J + (n + 5) * Q.W) * f with hg
  have w364312 : ∀ O : ValuationSubring R.Ω, (∀ a, ρ a ∈ O) →
      (R.u ∈ O → g ∈ O) ∧ (R.u ∉ O → g / R.u ^ ((n + 3) * Q.W) ∈ O) := by
    intro O hO
    have hQ : ∀ q : ℚ, (q : R.Ω) ∈ O := fun q => by simpa using hO q
    obtain ⟨ξ, -, w957550, hξ⟩ := w439759 O hQ
    obtain ⟨l, hl⟩ := w167635.2
    have hbase := (w080602.point X.K x w167635).1
    have hδ1 : O.valuation (ρ (aeval x (Q.δ Q.base l))) = 1 :=
      w560041.v511997 O (hO _) (by rw [← map_inv₀]; exact hO _) ((map_ne_zero ρ).2 hl)
    have w833823 : w927390 R.D ξ ∈ O := by
      refine w960237 n X R O ξ hO (fun hu1 => w957550 ?_)
      refine w560041.w115674 w335322 w080602 R w167635 w749051 O hQ one_ne_zero (by simp [hu1]) hbase
        (fun p => hO _) (l := l) ?_
      rw [inv_one, w560041.w955736]
      exact hδ1
    have w434634 : Q.w098372 x (O.comap ρ) 1 := by
      refine w080602.below X.K x _ w167635 (fun q => ValuationSubring.mem_comap.2 (hO _))
        ⟨(Q.base, x), hbase, fun p => ValuationSubring.mem_comap.2 (hO _), l, ?_⟩
      exact w560041.v511997 _ (ValuationSubring.mem_comap.2 (hO _))
        (ValuationSubring.mem_comap.2 (hO _)) hl
    have w955620 : Q.w098372 (Q.v439092 R x) O R.u := by
      have h := w946438 O 1 w434634
      rw [map_one, mul_one] at h
      exact h
    have hΛ : O.valuation (w927390 R.D ξ) ≤ 1 := (O.valuation_le_one_iff _).2 w833823
    have hpc : ∀ q, O.valuation (Q.pow (Q.v439092 R x) q) ≤ O.valuation R.u ^ Q.W := by
      intro q
      rw [hcone, w141207, map_mul, map_pow]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hO _))
    have hg1 : ∀ B, 1 ≤ B → (∀ q, O.valuation (Q.pow (Q.v439092 R x) q) ≤ B) →
        O.valuation g ≤ B ^ (n + 3) := by
      intro B hB1 w100873
      have h := hξ R.u w955620 B hB1 w100873 p₀
      have w759487 : R.u ^ J * (Q.pow (Q.v439092 R x) p₀ ^ (n + 5) * f) = g := by
        rw [hcone, w141207, w238426, map_one, mul_one, hg]
        ring
      rw [w759487] at h
      exact le_trans h (mul_le_of_le_one_right' (pow_le_one' hΛ _))
    constructor
    · intro hu
      have hu1 : O.valuation R.u ≤ 1 := (O.valuation_le_one_iff _).2 hu
      have h := hg1 1 le_rfl (fun q => le_trans (hpc q) (pow_le_one' hu1 _))
      rw [one_pow] at h
      exact (O.valuation_le_one_iff _).1 h
    · intro hu
      have hu1 : 1 ≤ O.valuation R.u :=
        le_of_lt (lt_of_not_ge (fun h => hu ((O.valuation_le_one_iff _).1 h)))
      have h := hg1 (O.valuation R.u ^ Q.W) (one_le_pow_of_one_le' hu1 _) hpc
      rw [← pow_mul, ← map_pow, mul_comm Q.W (n + 3)] at h
      obtain ⟨t, ht⟩ := (ValuationSubring.valuation_le_iff O _ _).1 h
      rw [← ht, mul_div_cancel_right₀ _ (pow_ne_zero _ hu0)]
      exact t.2
  obtain ⟨P, hPdeg, w676923⟩ := (w308541 X.K R.Ω R.u R.free).2 R.top g ((n + 3) * Q.W) w364312
  have hg0 : g ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) w029106
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at w676923
    exact hg0 w676923.symm
  set i' := P.natDegree with hi'
  set cc := P.leadingCoeff with hcc
  have w667389 : cc ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP0
  have w920433 : i' ≤ (n + 3) * Q.W := hPdeg
  set i := (n + 3) * Q.W - i' with hi
  have hii : i + i' = (n + 3) * Q.W := Nat.sub_add_cancel w920433
  have w592256 : ∀ a : X.K, a ≠ 0 → Transcendental X.K (R.u * ρ a) := by
    intro a ha
    have h := R.free.aeval (Polynomial.C a * Polynomial.X)
      (by rw [Polynomial.natDegree_C_mul_X a ha]; norm_num)
      (by rw [Polynomial.leadingCoeff_C_mul_X]; exact mem_nonZeroDivisors_of_ne_zero ha)
    have he : Polynomial.aeval R.u (Polynomial.C a * Polynomial.X) = R.u * ρ a := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm]
    rwa [he] at h
  have hres : ∀ a : X.K, a ≠ 0 →
      Polynomial.aeval (R.u * ρ a) (P.comp (Polynomial.C a⁻¹ * Polynomial.X)) = g := by
    intro a ha
    have ha' : ρ a ≠ 0 := (map_ne_zero ρ).2 ha
    rw [Polynomial.aeval_comp]
    have h : Polynomial.aeval (R.u * ρ a) (Polynomial.C a⁻¹ * Polynomial.X) = R.u := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show ρ a⁻¹ * (R.u * ρ a) = R.u
      rw [map_inv₀]
      field_simp
    rw [h, w676923]
  have core : ∀ (a : X.K) (O' : ValuationSubring R.Ω), a ≠ 0 → (∀ q : ℚ, (q : R.Ω) ∈ O') →
      w549286 X.K O' (R.u * ρ a) → Q.w098372 (Q.v439092 R x) O' (R.u * ρ a) → ∀ p p',
      ∃ ξ : Fin (n + 1) → R.Ω, (∀ i, ξ i ∈ gen (Q.v439092 R x)) ∧
        (Q.w767388 (Q.v439092 R x) O' → ∀ i, O'.valuation (ξ i) = 1) ∧
        O'.valuation (ρ (Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W)) ≤
          O'.valuation (w927390 R.D ξ) ^ (M * Q.W) := by
    intro a O' ha hQ' hG hB p p'
    obtain ⟨ξ, w457437, w957550, hξ⟩ := w439759 O' hQ'
    refine ⟨ξ, w457437, w957550, ?_⟩
    have : Nonempty (Fin Q.N) := ⟨p₀⟩
    obtain ⟨w603763, hps⟩ := Finite.exists_max (fun p => O'.valuation (ρ (Q.pow x p)))
    set Y := O'.valuation (ρ (Q.pow x w603763)) with hY
    have w722820 : 1 ≤ Y := by
      have h := hps p₀
      rw [w238426, map_one, map_one] at h
      exact h
    have hw1 : O'.valuation (R.u * ρ a) = 1 := hG.1
    set B := O'.valuation (Q.pow (Q.v439092 R x) w603763) with w259668
    have w969555 : O'.valuation (ρ (a ^ Q.W)) * B = Y := by
      rw [w259668, hcone, w141207, ← map_mul]
      have he : ρ (a ^ Q.W) * (R.u ^ Q.W * ρ (Q.pow x w603763)) =
          (R.u * ρ a) ^ Q.W * ρ (Q.pow x w603763) := by
        rw [map_pow]
        ring
      rw [he, map_mul, map_pow, hw1, one_pow, one_mul]
    have w100873 : ∀ q, O'.valuation (Q.pow (Q.v439092 R x) q) ≤ B := by
      intro q
      rw [w259668, hcone, w141207, w141207, map_mul, map_mul]
      exact mul_le_mul_right (hps q) _
    have hB1 : 1 ≤ B := by
      obtain ⟨q, w146431, hq⟩ := hB _ (w080602.point R.Ω _ w391261).1
      rw [map_zpow₀, hw1, one_zpow] at hq
      refine le_trans ?_ (w100873 q)
      have w190203 := hdisc q w146431
      simp only [System.pow, w190203, ↓reduceIte, map_pow]
      exact one_le_pow_of_one_le' hq _
    have h1 := hξ _ hB B hB1 w100873 w603763
    set Λ := O'.valuation (w927390 R.D ξ) with hΛ
    have w292498 := hG.2 (P.comp (Polynomial.C a⁻¹ * Polynomial.X)) i'
    rw [hres a ha, Polynomial.comp_C_mul_X_coeff] at w292498
    have w653112 : (R.u * ρ a) ^ J * (Q.pow (Q.v439092 R x) w603763 ^ (n + 5) * f) =
        ρ (a ^ J * Q.pow x w603763 ^ (n + 5)) * g := by
      rw [hcone, w141207, hg, map_mul, map_pow, map_pow]
      ring
    rw [w653112, map_mul] at h1
    have h2 : O'.valuation (ρ (a ^ J * Q.pow x w603763 ^ (n + 5))) *
        O'.valuation (ρ (P.coeff i' * a⁻¹ ^ i')) ≤ B ^ (n + 3) * Λ ^ M :=
      le_trans (mul_le_mul_right w292498 _) h1
    have h3 := mul_le_mul_right h2 (O'.valuation (ρ (a ^ Q.W)) ^ (n + 3))
    set T := O'.valuation (ρ (a ^ (J + i) * cc)) with hT
    have w036682 : (a ^ Q.W) ^ (n + 3) * a⁻¹ ^ i' = a ^ i := by
      rw [← pow_mul, show Q.W * (n + 3) = i + i' by rw [hii]; ring, pow_add, mul_assoc, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]
    have w298783 : (a ^ Q.W) ^ (n + 3) * ((a ^ J * Q.pow x w603763 ^ (n + 5)) * (P.coeff i' * a⁻¹ ^ i')) =
        Q.pow x w603763 ^ (n + 3) * (Q.pow x w603763 ^ 2 * (a ^ (J + i) * cc)) := by
      calc _ = Q.pow x w603763 ^ (n + 5) * a ^ J * P.coeff i' * ((a ^ Q.W) ^ (n + 3) * a⁻¹ ^ i') := by
            ring
        _ = _ := by
            rw [w036682, hcc, Polynomial.leadingCoeff]
            ring
    have hL : O'.valuation (ρ (a ^ Q.W)) ^ (n + 3) *
        (O'.valuation (ρ (a ^ J * Q.pow x w603763 ^ (n + 5))) *
        O'.valuation (ρ (P.coeff i' * a⁻¹ ^ i'))) = Y ^ (n + 3) * (Y ^ 2 * T) := by
      have h := congrArg (fun t => O'.valuation (ρ t)) w298783
      simp only [map_mul, map_pow] at h
      simp only [hY, hT, map_mul, map_pow]
      exact h
    have hR : O'.valuation (ρ (a ^ Q.W)) ^ (n + 3) * (B ^ (n + 3) * Λ ^ M) =
        Y ^ (n + 3) * Λ ^ M := by
      rw [← mul_assoc, ← mul_pow, w969555]
    rw [hL, hR] at h3
    have w853981 : 0 < Y ^ (n + 3) := pow_pos (lt_of_lt_of_le zero_lt_one w722820) _
    have h4 : Y ^ 2 * T ≤ Λ ^ M := (mul_le_mul_iff_of_pos_left w853981).1 h3
    have w216720 : T ≤ Λ ^ M := le_trans (le_mul_of_one_le_left' (one_le_pow_of_one_le' w722820 2)) h4
    have w667917 : Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W =
        Q.pow x p * Q.pow x p' * (a ^ (J + i) * cc) * (a ^ (J + i) * cc) ^ (Q.W - 1) := by
      rw [mul_assoc _ (a ^ (J + i) * cc), mul_pow_sub_one w547309.ne', mul_pow, ← pow_mul, mul_assoc]
    rw [w667917, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, map_mul, map_pow, ← hT]
    calc _ ≤ (Y * Y * T) * (Λ ^ M) ^ (Q.W - 1) :=
          mul_le_mul' (mul_le_mul_left (mul_le_mul' (hps p) (hps p')) _) (pow_le_pow_left' w216720 _)
      _ ≤ Λ ^ M * (Λ ^ M) ^ (Q.W - 1) := by
          refine mul_le_mul_left ?_ _
          exact (by rw [sq] : Y * Y * T = Y ^ 2 * T).trans_le h4
      _ = Λ ^ (M * Q.W) := by rw [mul_pow_sub_one w547309.ne', ← pow_mul]
  refine ⟨i, cc ^ Q.W, Nat.sub_le _ _, pow_ne_zero _ w667389, ?_, ?_⟩
  · intro a ha
    set K0 := gen (Q.v563462 a⁻¹ x) with hK0
    have hmem : ∀ p, Q.v563462 a⁻¹ x p ∈ (K0.toSubfield : Set X.K) :=
      fun p => IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
    have hd : ((Q.wt p₀).toNat : ℤ) = Q.wt p₀ := Int.toNat_of_nonneg w042023.le
    set d := (Q.wt p₀).toNat with w223204
    have w163277 : d ∣ Q.W := by
      have h := w664215 p₀ w042023.ne'
      rw [← hd] at h
      exact Int.natCast_dvd_natCast.1 h
    have w550566 : Q.W ∣ J := dvd_mul_of_dvd_right (by unfold System.v538031; exact dvd_mul_right _ _) j
    have w005232 := w560041.w751685 R x ha _ hmem
    have hud : R.u ^ d ∈ gen (Q.v439092 R x) := by
      have h : Q.v439092 R x p₀ = R.u ^ d := by
        rw [hcone]
        simp only [System.v563462, Function.comp_apply, w299240, map_one, mul_one]
        rw [← hd, zpow_natCast]
      rw [← h]
      exact IntermediateField.subset_adjoin _ _ ⟨p₀, rfl⟩
    have w589757 : R.u ^ (J + (n + 5) * Q.W) ∈ gen (Q.v439092 R x) := by
      obtain ⟨m, hm⟩ : d ∣ J + (n + 5) * Q.W :=
        dvd_add (w163277.trans w550566) (dvd_mul_of_dvd_right w163277 _)
      rw [hm, pow_mul]
      exact pow_mem hud _
    have hg' : g ∈ Subfield.closure (insert (R.u * ρ a) (ρ '' (K0.toSubfield : Set X.K))) :=
      Subfield.mul_mem _ (w005232 _ w589757) (w005232 _ w276893)
    have w734129 := (w308541 X.K R.Ω _ (w592256 a ha)).1 K0.toSubfield _
      (by rw [hres a ha]; exact hg') i'
    rw [Polynomial.comp_C_mul_X_coeff, IntermediateField.mem_toSubfield] at w734129
    have w437290 : a ^ d ∈ K0 := by
      have h : (a ^ d)⁻¹ ∈ K0 := by
        have h := hmem p₀
        simp only [System.v563462, w299240, mul_one, ← hd, zpow_natCast, inv_pow] at h
        exact h
      have h2 := K0.inv_mem h
      rwa [inv_inv] at h2
    have w437021 : a ^ Q.W ∈ K0 := by
      obtain ⟨m, hm⟩ := w163277
      rw [hm, pow_mul]
      exact pow_mem w437290 _
    have he : cc ^ Q.W = (P.coeff i' * a⁻¹ ^ i') ^ Q.W * (a ^ Q.W) ^ i' := by
      rw [hcc, Polynomial.leadingCoeff, mul_pow, mul_assoc, ← pow_mul, ← pow_mul, inv_pow,
        mul_comm i' Q.W, inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    rw [he]
    exact mul_mem (pow_mem w734129 _) (pow_mem w437021 _)
  intro p p'
  refine ⟨?_, ?_⟩
  · intro O a ha w868129 w619103
    obtain ⟨O', hc, hG⟩ := w214339 X.K R.Ω (R.u * ρ a) O (w592256 a ha)
    have hQ' : ∀ q : ℚ, (q : R.Ω) ∈ O' := by
      intro q
      have h : (q : X.K) ∈ O'.comap ρ := by
        rw [hc]
        simpa using w868129.1 q
      simpa using ValuationSubring.mem_comap.1 h
    have hB : Q.w098372 (Q.v439092 R x) O' (R.u * ρ a) := w946438 O' a (by rw [hc]; exact w619103)
    obtain ⟨ξ, w457437, -, hξ⟩ := core a O' ha hQ' hG hB p p'
    obtain ⟨u, u'', -, hF⟩ := w760459 n X X (RingHom.id _) R a O' (by simp) ha hG
      (by rw [RingHom.comp_id, hc]; exact w868129)
    have w833823 := (hF ξ (fun k => by
      have h := w560041.w751685 R x ha Set.univ (fun _ => trivial) _ (w457437 k)
      simpa [Set.image_univ] using h)).1
    refine ⟨u, ?_⟩
    have h : O'.valuation (ρ (Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W)) ≤
        O'.valuation (ρ (w927390 X.D u)) ^ (M * Q.W) :=
      le_trans hξ (pow_le_pow_left' (by simpa using w833823) _)
    show O.valuation _ ≤ O.valuation _ ^ _
    rw [← hc, ← map_pow, w560041.w251261]
    simpa [map_pow] using h
  · intro Y ι a z l x' z' b w094850 hb O w868129 w791811
    obtain ⟨w531758, ha, hz, hx', hz', w522544⟩ := w094850
    obtain ⟨w254642, w594065⟩ := ((w419093 n X).1 Y ι w531758).2.2.2 O
    obtain ⟨O', hc, hG⟩ := w214339 X.K R.Ω (R.u * ρ a) w254642 (w592256 a ha)
    have hcomp : O'.comap (ρ.comp ι) = O := by rw [← ValuationSubring.comap_comap, hc, w594065]
    have w869306 : ∀ y : Y.K, y ∈ O → ρ (ι y) ∈ O' := by
      intro y hy
      rw [← hcomp] at hy
      exact ValuationSubring.mem_comap.1 hy
    have hQ' : ∀ q : ℚ, (q : R.Ω) ∈ O' := fun q => by simpa using w869306 _ (w791811.1 q)
    have w376300 : ∀ p, z' p ∈ O := fun p => by simpa using w791811.2 p.succ
    have w550570 : (aeval z' (Q.δ z.1 l))⁻¹ ∈ O := by simpa using w791811.2 0
    have w146624 : aeval z' (Q.δ z.1 l) ∈ O := w560041.w713358 O (Q.δ z.1 l) w376300
    have w769512 : Q.v563462 a⁻¹ z.2 = ι ∘ z' := hz'.symm
    have w417284 : Q.w767388 (Q.v439092 R x) O' := by
      refine w560041.w115674 w335322 w080602 R w167635 w749051 O' hQ' ha hG.1 hz (l := l) ?_ ?_
      · intro q
        rw [w769512]
        exact w869306 _ (w376300 q)
      · rw [w769512, w560041.v713420]
        refine w560041.v511997 O' (w869306 _ w146624) ?_ ?_
        · rw [← map_inv₀, ← map_inv₀]
          exact w869306 _ w550570
        · exact (map_ne_zero _).2 ((map_ne_zero _).2 w522544)
    have hB1 := w080602.below R.Ω _ O' w391261 hQ' w417284
    have hB : Q.w098372 (Q.v439092 R x) O' (R.u * ρ a) := by
      intro w hw
      obtain ⟨q, hq, h⟩ := hB1 w hw
      refine ⟨q, hq, ?_⟩
      rw [map_zpow₀, hG.1]
      rw [map_zpow₀, map_one] at h
      exact h
    obtain ⟨ξ, w457437, w957550, hξ⟩ := core a O' ha hQ' hG hB p p'
    obtain ⟨u, u', hu', hF⟩ := w760459 n X Y ι R a O' w531758 ha hG (by rw [hcomp]; exact w868129)
    have w833823 := (hF ξ (fun k => by
      have h := w560041.w751685 R x ha (Set.range ι)
        (fun q => ⟨x' q, congrFun hx' q⟩) _ (w457437 k)
      rwa [← Set.range_comp] at h)).2 (w957550 w417284)
    refine ⟨u', fun k => ?_, ?_⟩
    · have h := hu' k
      rw [← hcomp]
      apply le_antisymm
      · rw [← (ValuationSubring.valuation _).map_one, w560041.w251261]
        simpa using h.le
      · rw [← (ValuationSubring.valuation _).map_one, w560041.w251261]
        simpa using h.ge
    · have h : O'.valuation (ρ (ι b)) ≤ O'.valuation (ρ (ι (w927390 Y.D u'))) ^ (M * Q.W) := by
        rw [hb]
        exact le_trans hξ (pow_le_pow_left' w833823 _)
      show O.valuation _ ≤ O.valuation _ ^ _
      rw [← hcomp, ← map_pow, w560041.w251261]
      simpa [map_pow] using h

end w439130.w705092.Cone
