import P.M87475

noncomputable section

namespace w439130.w494928

open MvPolynomial NumberField Module Height V V.w618655 v518328 w772194 w705092.Cone w705092.w374723


namespace w653119

open Polynomial in
theorem w812593 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra F K]
    (R : Subalgebra ℚ K) (A : Subalgebra F K) (a σ : K) (p : R[X]) (hp : p.Monic)
    (ha : p.eval₂ (algebraMap R K) a = 0)
    (hσ : σ ∈ A) (hc : ∀ k, σ * (p.coeff k : K) ∈ A) : IsIntegral A (σ * a) := by
  have w795580 : (p.map (algebraMap R K)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R K) p
  have hlift : (p.map (algebraMap R K)).scaleRoots σ ∈ lifts (algebraMap A K) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [coeff_scaleRoots, Polynomial.coeff_map, w795580]
    rcases lt_or_ge k p.natDegree with hk | hk
    · obtain ⟨j, hj⟩ : ∃ j, p.natDegree - k = j + 1 := ⟨p.natDegree - k - 1, by omega⟩
      rw [hj, pow_succ]
      refine ⟨⟨_, A.mul_mem (hc k) (A.pow_mem hσ j)⟩, ?_⟩
      change σ * (p.coeff k : K) * σ ^ j = (p.coeff k : K) * (σ ^ j * σ)
      ring
    · rw [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]
      rcases eq_or_lt_of_le hk with h | h
      · rw [← h]
        have h1 : p.coeff p.natDegree = 1 := hp
        rw [h1, map_one]
        exact ⟨1, map_one _⟩
      · rw [coeff_eq_zero_of_natDegree_lt h, map_zero]
        exact ⟨0, map_zero _⟩
  have w295639 : ((p.map (algebraMap R K)).scaleRoots σ).Monic :=
    (monic_scaleRoots_iff σ).mpr (hp.map _)
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift w295639
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq]
  have h2 := scaleRoots_eval₂_mul (p := p.map (algebraMap R K)) (RingHom.id K) a σ
  simp only [RingHom.id_apply] at h2
  rw [Polynomial.eval, h2, ← Polynomial.eval, Polynomial.eval_map, ha, mul_zero]

theorem w663993 {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (y : K)
    (h : IsIntegral (Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ)) y) :
    IsIntegral (ring τ) y := by
  have hle : ∀ z ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ), z ∈ ring τ := by
    intro z hz
    have hz' : z ∈ (Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ)).restrictScalars ℚ :=
      hz
    rw [Algebra.Subalgebra.restrictScalars_adjoin] at hz'
    refine SetLike.le_def.mp (sup_le ?_ le_rfl) hz'
    rintro _ ⟨w, rfl⟩
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp w.2
    change (w : K) ∈ ring τ
    rw [← hr]
    exact Subalgebra.algebraMap_mem _ r
  let φ : Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ) →+* ring τ :=
    { toFun := fun z => ⟨z, hle z z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  simpa using IsIntegral.map_of_comp_eq φ (RingHom.id K) rfl h

theorem w835024 {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (h : ∀ a b, A a b ∈ O) : A.det ∈ O := by
  have hA : A = O.subtype.mapMatrix (Matrix.of fun a b => (⟨A a b, h a b⟩ : O)) := by
    ext a b; rfl
  rw [hA, ← RingHom.map_det]
  exact (Matrix.det (Matrix.of fun a b => (⟨A a b, h a b⟩ : O))).2

theorem w402103 {K : Type} [Field K] {σ : Type} [Fintype σ] (O : ValuationSubring K)
    (y : σ → K) (P : MvPolynomial σ ℤ) (N : ℕ) (hP : P.totalDegree ≤ N) (B : O.ValueGroup)
    (hB : 1 ≤ B) (hy : ∀ i, O.valuation (y i) ≤ B) : O.valuation (aeval y P) ≤ B ^ N := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [O.valuation_le_one_iff]
    simp
  have h2 : O.valuation (∏ i, y i ^ d i) ≤ B ^ N := by
    rw [map_prod]
    calc ∏ i, O.valuation (y i ^ d i) ≤ ∏ i, B ^ d i :=
          Finset.prod_le_prod fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hy i) _
      _ = B ^ ∑ i, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ B ^ N := by
          refine pow_le_pow_right' hB ?_
          have := MvPolynomial.le_totalDegree hd
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
          omega
  calc _ ≤ 1 * B ^ N := mul_le_mul' h1 h2
    _ = B ^ N := one_mul _

theorem w835049 {K : Type} [Field K] {N e : ℕ} (P : MvPolynomial (Fin N) ℤ)
    (hP : P.IsHomogeneous e) (c : K) (y : Fin N → K) :
    aeval (fun i => c * y i) P = c ^ e * aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have w795580 := hP (MvPolynomial.mem_support_iff.mp hd)
  have : ∑ i, d i = e := by
    rw [← w795580, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [this]
  ring

theorem w765690 {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval τ H ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hH
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
  rw [map_zero]
  exact hτ (h.trans (map_zero _).symm)

theorem w713358 {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ} (y : Fin n → K)
    (p : MvPolynomial (Fin n) F) : aeval y p ∈ Algebra.adjoin F (Set.range y) := by
  rw [← MvPolynomial.aeval_range]
  exact ⟨p, rfl⟩

abbrev w399167 {M : ℕ} (X : w379801 M) : w523590 X.n where
  K := X.K
  τ := X.x ∘ X.T
  D := X.D
  basis := X.basis
  dual := fun i j => X.dual i j
  fg := by
    classical
    exact ⟨Finset.univ.image X.x, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact X.top⟩

theorem w294797 {M : ℕ} (X : w379801 M) (u : Fin X.n → X.K) :
    X.v542752 u = w705092.w927390 (⇑(w399167 X).D) u := by
  unfold w379801.v542752 w705092.w927390
  rw [← Matrix.det_transpose]
  rfl

theorem v903378 {M : ℕ} (X : w379801 M) (O : ValuationSubring X.K) :
    ∃ b, X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O := by
  obtain ⟨b, hb⟩ := Finite.exists_max (fun k => O.valuation (X.x k))
  have hb1 : 1 ≤ O.valuation (X.x b) := by simpa [X.one] using hb 0
  have w055743 : X.x b ≠ 0 := by
    intro h
    rw [h, map_zero] at hb1
    exact absurd hb1 (not_le.mpr zero_lt_one)
  refine ⟨b, w055743, fun i => (O.valuation_le_one_iff _).mp ?_⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hb i) zero_le

theorem w192295 {K : Type} [Field K] (O : ValuationSubring K) (c f w698452 V : K) (m i : ℕ)
    (hxb : w698452 ≠ 0) (hV : V ≠ 0) (hF : f / (w698452 ^ i * V ^ m) ∈ O) (W : O.ValueGroup)
    (h1 : O.valuation (c * w698452) ≤ W) (h2 : O.valuation (c * V) ≤ W) :
    O.valuation (c ^ (m + i) * f) ≤ W ^ (m + i) := by
  have : c ^ (m + i) * f = f / (w698452 ^ i * V ^ m) * ((c * w698452) ^ i * (c * V) ^ m) := by
    field_simp
    ring
  rw [this, map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ 1 * (W ^ i * W ^ m) :=
        mul_le_mul' ((O.valuation_le_one_iff _).mpr hF)
          (mul_le_mul' (pow_le_pow_left' h1 i) (pow_le_pow_left' h2 m))
    _ = W ^ (m + i) := by rw [one_mul, ← pow_add, add_comm]

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w968506 {K : Type} [CommRing K] {n : ℕ} {y : Fin n → K} {x : K} {g g' : ℕ}
    (h : w854558 g y x) (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, w586498 hb hg, hz⟩

theorem w014367 {G G' : ℕ → ℕ} (h : Lift G G') (g e : ℕ) (he : e ≤ g) :
    G (g + 1) * (e + 2) ≤ G' g := by
  obtain ⟨⟨hmono, hG⟩, w571671⟩ := h
  have w112245 : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) _) (hG b)
  have hsq : ∀ b, b * b ≤ G b := fun b => by
    have := hG b
    calc b * b ≤ (b + 2) ^ 2 := by nlinarith
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := this
  have w453135 : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => intro b; rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans ((Nat.le_add_right _ 2).trans (w112245 _))
  have w295639 : ∀ k a b, a ≤ b → G^[k] a ≤ G^[k] b := fun k => (hmono.iterate k)
  set y := G (G g)
  have h1 : G (g + 1) ≤ y := hmono ((Nat.le_add_right _ 1).trans (by have := w112245 g; omega))
  have h2 : e + 2 ≤ y := by
    have := w112245 g
    have := w112245 (G g)
    have := hmono (show g ≤ G g by omega)
    omega
  have h3 : y * y ≤ G^[3] g := by
    have := hsq y
    simpa [Function.iterate_succ_apply', y] using this
  have h4 : G^[3] g ≤ G^[99] g := by
    have := w453135 96 (G^[3] g)
    rwa [← Function.iterate_add_apply] at this
  calc G (g + 1) * (e + 2) ≤ y * y := Nat.mul_le_mul h1 h2
    _ ≤ G' g := h3.trans (h4.trans (w571671 g))

section finite

variable {M : ℕ} (X : w379801 M) (q : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K))
  (v : Valuation X.K (WithZero (Multiplicative ℤ))) (R w808137 : Subalgebra ℚ X.K)
  (hq : Prime q) (hind : AlgebraicIndependent (⊥ : IntermediateField ℚ X.K) (X.x ∘ X.T))
  (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
    ¬ q ∣ b ∧ x * aeval (X.x ∘ X.T) b = aeval (X.x ∘ X.T) a)
  (hB : ∀ x, x ∈ w808137 ↔ IsIntegral R x) (w500740 : ∀ b ∈ w808137, v b ≤ 1)
include hq hind hR hB w500740

theorem w949280 (p : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K)) :
    aeval (X.x ∘ X.T) p ∈ v.valuationSubring ∧
      (¬ q ∣ p → (aeval (X.x ∘ X.T) p)⁻¹ ∈ v.valuationSubring) := by
  have w544230 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
    w500740 x ((hB x).mpr (isIntegral_algebraMap (x := (⟨x, hx⟩ : R))))
  refine ⟨(v.mem_valuationSubring_iff _).mpr (w544230 _ ((hR _).mpr ⟨p, 1, hq.not_dvd_one, by simp⟩)),
    fun hp => (v.mem_valuationSubring_iff _).mpr (w544230 _ ((hR _).mpr ⟨1, p, hp, ?_⟩))⟩
  have hp0 : p ≠ 0 := by rintro rfl; exact hp (dvd_zero q)
  have : aeval (X.x ∘ X.T) p ≠ 0 := fun h => hp0 (hind (h.trans (map_zero _).symm))
  simp [this]

theorem w675455 (j : Fin X.n)
    (hD : ∀ y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (a : X.K) (ha : a ∈ w808137) : X.D j a ∈ v.valuationSubring := by
  classical
  obtain ⟨p, w527694, hpa⟩ := (hB a).mp ha
  have w734129 : ∀ k, ∃ α β : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
      ¬ q ∣ β ∧ (p.coeff k : X.K) * aeval (X.x ∘ X.T) β = aeval (X.x ∘ X.T) α :=
    fun k => (hR _).mp (p.coeff k).2
  choose α β hβ hαβ using w734129
  set S := ∏ k ∈ Finset.range (p.natDegree + 1), β k with w677583
  have hS : ¬ q ∣ S := by
    rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact hβ k hk
  set A := Algebra.adjoin (⊥ : IntermediateField ℚ X.K) (Set.range (X.x ∘ X.T))
  have w492202 : aeval (X.x ∘ X.T) S ∈ A := w713358 _ _
  have hc : ∀ k, aeval (X.x ∘ X.T) S * (p.coeff k : X.K) ∈ A := by
    intro k
    by_cases hk : k ∈ Finset.range (p.natDegree + 1)
    · have : aeval (X.x ∘ X.T) S * (p.coeff k : X.K) = aeval (X.x ∘ X.T) (α k) *
          aeval (X.x ∘ X.T) (∏ l ∈ (Finset.range (p.natDegree + 1)).erase k, β l) := by
        rw [← hαβ k, w677583, ← Finset.mul_prod_erase _ _ hk, map_mul]
        ring
      rw [this]
      exact A.mul_mem (w713358 _ _)
        (w713358 _ _)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk; omega)]
      simp
  have hint : IsIntegral (ring (X.x ∘ X.T)) (aeval (X.x ∘ X.T) S * a) :=
    w663993 _ _ (w812593 R A a _ p w527694 hpa w492202 hc)
  have w134687 : IsIntegral (ring (X.x ∘ X.T)) (aeval (X.x ∘ X.T) S) :=
    w663993 _ _ (isIntegral_algebraMap (x := (⟨_, w492202⟩ : A)))
  have h1 := hD _ hint
  have h2 := hD _ w134687
  obtain ⟨-, w201214⟩ := w949280 X q v R w808137 hq hind hR hB w500740 S
  have w201214 := w201214 hS
  have w278159 : a ∈ v.valuationSubring := (v.mem_valuationSubring_iff _).mpr (w500740 a ha)
  have hS0 : S ≠ 0 := by rintro h; exact hS (h ▸ dvd_zero q)
  have w732630 : aeval (X.x ∘ X.T) S ≠ 0 := fun h => hS0 (hind (h.trans (map_zero _).symm))
  have : X.D j a = (aeval (X.x ∘ X.T) S)⁻¹ * (X.D j (aeval (X.x ∘ X.T) S * a) -
      a * X.D j (aeval (X.x ∘ X.T) S)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [this]
  exact mul_mem w201214 (sub_mem h1 (mul_mem w278159 h2))

theorem w061378 (j : Fin X.n)
    (hD : ∀ y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ w808137, ∃ b ∈ w808137, v b = 1 ∧ x * b = a)
    (w : X.K) (hw : v w = 1) : X.D j w ∈ v.valuationSubring := by
  obtain ⟨a, ha, b, hb, hvb, hwb⟩ := hunit w hw
  have w055743 : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvb
    exact zero_ne_one hvb
  have w804725 : b⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hvb, inv_one]
  have w322930 : w ∈ v.valuationSubring := (v.mem_valuationSubring_iff _).mpr hw.le
  have h1 := w675455 X q v R w808137 hq hind hR hB w500740 j hD a ha
  have h2 := w675455 X q v R w808137 hq hind hR hB w500740 j hD b hb
  have : X.D j w = b⁻¹ * (X.D j a - w * X.D j b) := by
    rw [← hwb, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [this]
  exact mul_mem w804725 (sub_mem h1 (mul_mem w322930 h2))

theorem w928947
    (hD : ∀ j y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ w808137, ∃ b ∈ w808137, v b = 1 ∧ x * b = a)
    (u : Fin X.n → X.K) (hu : ∀ l, v.valuationSubring.valuation (u l) = 1) :
    w705092.w927390 (⇑X.D) u ∈ v.valuationSubring := by
  apply w835024
  intro a l
  simp only [Matrix.of_apply]
  have hvu : v (u l) = 1 := by
    have := (v.isEquiv_valuation_valuationSubring.eq_iff (r := u l) (s := 1)).mpr
      (by rw [hu, map_one])
    rwa [map_one] at this
  rw [div_eq_mul_inv]
  refine mul_mem (w061378 X q v R w808137 hq hind hR hB w500740 a (hD a) hunit (u l) hvu) ?_
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, hvu, inv_one]

end finite

section core

variable {M r : ℕ} (X : w379801 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (w271445 : Fin r) (E : ℕ)
  (w768333 Hc : MvPolynomial (Fin X.n) ℤ)

abbrev den : X.K :=
  aeval (X.x ∘ X.T) w768333 * aeval (X.x ∘ X.T) Hc ^ (E + 1) * aeval X.x (B w271445)

theorem v539822 (hE : (B w271445).IsHomogeneous E) (b : Fin (M + 1)) (hb : X.x b ≠ 0) :
    aeval X.x (B w271445) = X.x b ^ E * aeval (fun i => X.x i / X.x b) (B w271445) := by
  conv_lhs => rw [show X.x = fun i => X.x b * (X.x i / X.x b) from funext fun i => by field_simp]
  exact w835049 _ hE _ _

theorem v537254 (hE : (B w271445).IsHomogeneous E) (O : ValuationSubring X.K) (w157548 : w556954 X.n O)
    (W : O.ValueGroup) (w774246 : O.valuation (aeval (X.x ∘ X.T) w768333) ≤ W)
    (hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ W)
    (w144612 : ∀ b u, X.x b ≠ 0 → (∀ k, X.x k / X.x b ∈ O) → X.v542752 u ≠ 0 →
      ((∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1) →
        ∀ l, O.valuation (u l) = 1) → O.valuation (den X B w271445 E w768333 Hc * X.v542752 u) ≤ W ^ (E + 2))
    (m i : ℕ) (f : X.K) (hf : X.w884518 B m i f) :
    O.valuation (den X B w271445 E w768333 Hc ^ (m + i) * f) ≤ (W ^ (E + 2)) ^ (m + i) := by
  obtain ⟨b, w055743, hbO⟩ := v903378 X O
  obtain ⟨u, hu0, hF, w114966⟩ := hf O b w157548 w055743 hbO
  refine w192295 O _ f (X.x b) (X.v542752 u) m i w055743 hu0 hF _ ?_ (w144612 b u w055743 hbO hu0 w114966)
  have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B w271445)) ≤ 1 := by
    have := w402103 O (fun i => X.x i / X.x b) (B w271445) _ le_rfl 1 le_rfl
      (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
    rwa [one_pow] at this
  have : den X B w271445 E w768333 Hc * X.x b = aeval (X.x ∘ X.T) w768333 *
      (aeval (X.x ∘ X.T) Hc * X.x b) ^ (E + 1) * aeval (fun i => X.x i / X.x b) (B w271445) := by
    rw [den, v539822 X B w271445 E hE b w055743]
    ring
  rw [this, map_mul, map_mul, map_pow]
  calc _ ≤ W * W ^ (E + 1) * 1 := mul_le_mul' (mul_le_mul' w774246 (pow_le_pow_left' (hAx b) _)) hβ
    _ = W ^ (E + 2) := by rw [mul_one, ← pow_succ']

theorem w045314 (hE : (B w271445).IsHomogeneous E) (b : Fin (M + 1)) (hb : X.x b ≠ 0) :
    den X B w271445 E w768333 Hc = aeval (X.x ∘ X.T) w768333 * aeval (X.x ∘ X.T) Hc *
      (aeval (X.x ∘ X.T) Hc * X.x b) ^ E * aeval (fun i => X.x i / X.x b) (B w271445) := by
  rw [den, v539822 X B w271445 E hE b hb]
  ring

end core

end w653119

theorem w653119 : w982618 := by
  intro pole divisor G G' hlift w550113 bound clear g M r B e X w270241 hX hB
  obtain ⟨w271445, hj0⟩ := hB
  have hM : M ≤ g := by have := w270241.1; omega
  have hind : AlgebraicIndependent ℚ (X.x ∘ X.T) := X.basis.1
  have hn : X.n ≤ M + 1 := by
    have hT : Function.Injective X.T := Function.Injective.of_comp hind.injective
    simpa using Fintype.card_le_of_injective X.T hT
  have w977943 : w678714 (g + 1) (w653119.w399167 X).τ :=
    ⟨hind, by omega, M + 1, by omega, X.x,
      fun l => w653119.w968506 (hX l) (by omega), X.top⟩
  obtain ⟨w768333, w120801, w773442, w774246⟩ := (bound (g + 1) X.n (w653119.w399167 X) w977943).1
  obtain ⟨Hc, w534096, w529800, -, w069535⟩ := clear (g + 1) X.n (by omega)
  have w608411 : B w271445 ≠ 0 := by
    rintro h
    rw [h, map_zero] at hj0
    exact hj0 rfl
  have hE := (w270241.2.1 w271445).1
  have w109029 : e w271445 ≤ g := by
    rw [← hE.totalDegree w608411]
    exact (w270241.2.1 w271445).2.1
  set E := e w271445 with w730890
  have w671926 : aeval (X.x ∘ X.T) Hc ≠ 0 := w653119.w765690 hind w534096
  refine ⟨w653119.den X B w271445 E w768333 Hc, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (w653119.w765690 hind w120801) (pow_ne_zero _ w671926)) hj0
  intro m i f hf
  refine ⟨?_, ?_⟩
  · by_contra hni
    have w789912 : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (X.x ∘ X.T) := by
      refine ⟨hind.extendScalars _, fun s hs hsub => X.basis.2 s ?_ hsub⟩
      exact hs.restrictScalars (algebraMap ℚ (⊥ : IntermediateField ℚ X.K)).injective
    have hfg : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG := by
      apply IntermediateField.FG.of_restrictScalars (K := ℚ)
      rw [IntermediateField.restrictScalars_top]
      exact (w653119.w399167 X).fg
    obtain ⟨q, v, R, w808137, -, hq, w447984, w008990, hR, hB1, -, w500740, hunit⟩ :=
      pole X.K ⊥ hfg X.n (X.x ∘ X.T) w789912 _ (fun h => hni (w653119.w663993 _ _ h))
    have heq := v.isEquiv_valuation_valuationSubring
    set ι := algebraMap ℚ (⊥ : IntermediateField ℚ X.K) with w517149
    have w867660 : Function.Surjective ι := fun w =>
      ⟨IntermediateField.botEquiv ℚ X.K w, by
        rw [w517149, ← IntermediateField.botEquiv_symm, AlgEquiv.symm_apply_apply]⟩
    have hψ : Function.Bijective (MvPolynomial.map (σ := Fin X.n) ι) :=
      ⟨MvPolynomial.map_injective _ ι.injective, MvPolynomial.map_surjective _ w867660⟩
    set w208323 := RingEquiv.ofBijective _ hψ
    obtain ⟨q', rfl⟩ := hψ.2 q
    have hq' : Prime q' := (MulEquiv.prime_iff w208323).mp hq
    have w372025 : ∀ p : MvPolynomial (Fin X.n) ℚ,
        aeval (X.x ∘ X.T) (MvPolynomial.map ι p) = aeval (X.x ∘ X.T) p := fun p =>
      MvPolynomial.aeval_map_algebraMap _ _ _
    have hnd : ∀ c, ¬ q' ∣ c → ¬ MvPolynomial.map ι q' ∣ MvPolynomial.map ι c := by
      intro c hc h
      apply hc
      have := map_dvd w208323.symm h
      rwa [show MvPolynomial.map ι q' = w208323 q' from rfl, show MvPolynomial.map ι c = w208323 c from rfl,
        RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at this
    have w527694 := fun p => w653119.w949280 X _ v R w808137 hq w789912.1 hR hB1 w500740 p
    set O := v.valuationSubring
    have w993450 : ∀ k, (X.x ∘ X.T) k ∈ O := fun k => by simpa using (w527694 (MvPolynomial.X k)).1
    have hcont : w032380 O (X.x ∘ X.T) := ⟨fun r' => by
      simpa using (w527694 (MvPolynomial.C (ι r'))).1, w993450⟩
    have w373463 : ∀ c, ¬ q' ∣ c → O.valuation (aeval (X.x ∘ X.T) c) = 1 := by
      intro c hc
      obtain ⟨h1, h2⟩ := w527694 (MvPolynomial.map ι c)
      have h2 := h2 (hnd c hc)
      rw [w372025] at h1 h2
      rw [← O.valuation_le_one_iff] at h1 h2
      rw [map_inv₀] at h2
      have hc0 : c ≠ 0 := by rintro rfl; exact hc (dvd_zero _)
      have hx0 : aeval (X.x ∘ X.T) c ≠ 0 := fun h => hc0 (hind (h.trans (map_zero _).symm))
      exact le_antisymm h1 ((inv_le_one₀ ((Valuation.pos_iff _).mpr hx0)).mp h2)
    have w883363 : O.valuation (aeval (X.x ∘ X.T) q') < 1 := by
      rw [← w372025]
      have := (heq.lt_iff_lt (x := aeval (X.x ∘ X.T) (MvPolynomial.map ι q')) (y := 1)).mp
        (by rwa [map_one])
      rwa [map_one] at this
    obtain ⟨w526433, w148902⟩ := (divisor X.n (w653119.w399167 X) O).1 q' hq' hcont w883363 w373463
    have w969680 := (divisor X.n (w653119.w399167 X) O).2.2
    have w399561 : ∀ k, O.valuation ((X.x ∘ X.T) k) ≤ 1 := fun k =>
      (O.valuation_le_one_iff _).mpr (w993450 k)
    have w505752 : O.valuation (aeval (X.x ∘ X.T) w768333) ≤ 1 := by
      simpa using w653119.w402103 O _ w768333 _ le_rfl 1 le_rfl w399561
    have hA1 : O.valuation (aeval (X.x ∘ X.T) Hc) ≤ 1 := by
      simpa using w653119.w402103 O _ Hc _ le_rfl 1 le_rfl w399561
    have hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ 1 := fun k => by
      simpa using w069535 (w653119.w399167 X) O (X.x k)
        (w653119.w968506 (hX k) (by omega)) 1 le_rfl w399561
    have key := w653119.v537254 X B w271445 E w768333 Hc hE O w526433 1 w505752 hAx ?_ m i f hf
    · rw [one_pow, one_pow, O.valuation_le_one_iff] at key
      exact absurd ((v.mem_valuationSubring_iff _).mp key) (not_le.mpr w447984)
    intro b u w055743 hbO hu0 w114966
    rw [one_pow, w653119.w294797]
    have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B w271445)) ≤ 1 := by
      simpa using w653119.w402103 O (fun i => X.x i / X.x b) (B w271445) _ le_rfl 1 le_rfl
        (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
    have hden := w653119.w045314 X B w271445 E w768333 Hc hE b w055743
    rw [hden]
    set A := aeval (X.x ∘ X.T) Hc
    set β := aeval (fun i => X.x i / X.x b) (B w271445)
    set V := w705092.w927390 (⇑(w653119.w399167 X).D) u
    by_cases hdvd : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) w768333
    · obtain ⟨r', hr'⟩ := hdvd
      have w971259 : aeval (X.x ∘ X.T) w768333 = aeval (X.x ∘ X.T) q' * aeval (X.x ∘ X.T) r' := by
        rw [← MvPolynomial.aeval_map_algebraMap ℚ, hr', map_mul]
      have w086762 : O.valuation (aeval (X.x ∘ X.T) r') ≤ 1 := by
        rw [O.valuation_le_one_iff, ← w372025]
        exact (w527694 _).1
      have hqv : O.valuation (aeval (X.x ∘ X.T) q' * V) ≤ 1 :=
        (O.valuation_le_one_iff _).mpr (w148902 u)
      have : aeval (X.x ∘ X.T) w768333 * A * (A * X.x b) ^ E * β * V =
          aeval (X.x ∘ X.T) q' * V * aeval (X.x ∘ X.T) r' * A * (A * X.x b) ^ E * β := by
        rw [w971259]
        ring
      rw [this, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow]
      calc _ ≤ 1 * 1 * 1 * 1 ^ E * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hqv w086762) hA1)
              (pow_le_pow_left' (hAx b) _)) hβ
        _ = 1 := by simp
    · have hu1 : O.valuation (aeval (X.x ∘ X.T) w768333) = 1 := by
        rw [← MvPolynomial.aeval_map_algebraMap ℚ]
        exact w373463 _ hdvd
      have hD : ∀ j y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ O := fun j y hy =>
        w774246 O hcont hu1 y hy j
      have hreg := w653119.w928947 X _ v R w808137 hq w789912.1 hR hB1 w500740 hD hunit
      by_cases hc : ∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1
      · have w573381 : O.valuation V ≤ 1 := (O.valuation_le_one_iff _).mpr (hreg u (w114966 hc))
        rw [map_mul, map_mul, map_mul, map_mul, map_pow]
        calc _ ≤ 1 * 1 * 1 ^ E * 1 * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' w505752 hA1)
                (pow_le_pow_left' (hAx b) _)) hβ) w573381
          _ = 1 := by simp
      · push Not at hc
        have w885866 : O.valuation β < 1 := lt_of_le_of_ne hβ (hc w271445)
        have w452736 : (A * X.x b) ^ E * β ≠ 0 := by
          have : (A * X.x b) ^ E * β = A ^ E * aeval X.x (B w271445) := by
            rw [w653119.v539822 X B w271445 E hE b w055743]
            ring
          rw [this]
          exact mul_ne_zero (pow_ne_zero _ w671926) hj0
        have w610826 : O.valuation ((A * X.x b) ^ E * β) < 1 := by
          rw [map_mul, map_pow]
          calc _ ≤ 1 ^ E * O.valuation β := mul_le_mul' (pow_le_pow_left' (hAx b) _) le_rfl
            _ < 1 := by rw [one_pow, one_mul]; exact w885866
        obtain ⟨u₀, w407711, hle⟩ := w969680 _ w452736 w526433 w610826
        have h2 : O.valuation ((A * X.x b) ^ E * β * V) ≤ 1 := by
          refine (hle u).trans ?_
          rw [pow_one]
          exact (O.valuation_le_one_iff _).mpr (hreg u₀ w407711)
        have : aeval (X.x ∘ X.T) w768333 * A * (A * X.x b) ^ E * β * V =
            aeval (X.x ∘ X.T) w768333 * A * ((A * X.x b) ^ E * β * V) := by ring
        rw [this, map_mul, map_mul]
        calc _ ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' w505752 hA1) h2
          _ = 1 := by simp
  · intro l O hO
    obtain ⟨⟨-, hz⟩, w147078, -⟩ := hO 0
    have w551961 : (X.x ∘ X.T) l ≠ 0 := by
      intro h
      exact (hind.transcendental l).ne_zero h
    have w642605 : 1 < O.valuation ((X.x ∘ X.T) l) := by
      rw [Function.update_self, map_inv₀] at w147078
      exact (inv_lt_one₀ ((Valuation.pos_iff _).mpr w551961)).mp w147078
    have w473606 : ∀ k, O.valuation ((X.x ∘ X.T) k) ≤ O.valuation ((X.x ∘ X.T) l) := by
      intro k
      by_cases hk : k = l
      · rw [hk]
      have := hz k
      rw [Function.update_of_ne hk] at this
      exact ((O.valuation_le_one_iff _).mpr this).trans w642605.le
    obtain ⟨w526433, w457669⟩ := (divisor X.n (w653119.w399167 X) O).2.1 l hO
    set w144611 := O.valuation ((X.x ∘ X.T) l) with w044736
    set N := G (g + 1) with w902749
    have w897435 : 1 ≤ w144611 := w642605.le
    have w248094 : O.valuation (aeval (X.x ∘ X.T) w768333) ≤ w144611 ^ N :=
      w653119.w402103 O _ w768333 N w773442.1 w144611 w897435 w473606
    have hAB : O.valuation (aeval (X.x ∘ X.T) Hc) ≤ w144611 ^ N :=
      w653119.w402103 O _ Hc N w529800.1 w144611 w897435 w473606
    have hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ w144611 ^ N := fun k =>
      w069535 (w653119.w399167 X) O (X.x k) (w653119.w968506 (hX k) (by omega))
        w144611 w897435 w473606
    have key := w653119.v537254 X B w271445 E w768333 Hc hE O w526433 (w144611 ^ N) w248094 hAx ?_ m i f hf
    · rw [← O.valuation_le_one_iff, map_div₀, map_pow]
      refine div_le_one_of_le₀ (key.trans ?_) zero_le
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      refine pow_le_pow_right' w897435 ?_
      have := w653119.w014367 hlift g E w109029
      rw [← w902749] at this
      exact Nat.mul_le_mul_right _ this
    · intro b u w055743 hbO hu0 _
      have hvol : O.valuation (X.v542752 u) ≤ 1 := by
        rw [w653119.w294797, O.valuation_le_one_iff]
        exact w457669 u
      have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B w271445)) ≤ 1 := by
        have := w653119.w402103 O (fun i => X.x i / X.x b) (B w271445) _ le_rfl 1 le_rfl
          (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
        rwa [one_pow] at this
      rw [w653119.w045314 X B w271445 E w768333 Hc hE b w055743, map_mul, map_mul, map_mul, map_mul,
        map_pow]
      calc _ ≤ w144611 ^ N * w144611 ^ N * (w144611 ^ N) ^ E * 1 * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' w248094 hAB)
              (pow_le_pow_left' (hAx b) _)) hβ) hvol
        _ = (w144611 ^ N) ^ (E + 2) := by rw [mul_one, mul_one, pow_add, mul_comm, sq]

end w439130.w494928
