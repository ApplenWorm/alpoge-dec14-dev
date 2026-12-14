import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w857124

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem w141057 {E : IntermediateField L K} (D : ValuationSubring E) :
    ∃ O : ValuationSubring K, O.comap (algebraMap E K) = D := by
  obtain ⟨A, hA, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap E K).comp D.subtype)
  refine ⟨A, le_antisymm (fun x hx => ?_) fun x hx => hA ⟨x, hx⟩⟩
  by_contra hxD
  have hx0 : x ≠ 0 := fun h => hxD (h ▸ D.zero_mem)
  have hinv : x⁻¹ ∈ D := (D.mem_or_inv_mem x).resolve_left hxD
  have hunit : IsUnit (((algebraMap E K).comp D.subtype).codRestrict A.toSubring hA
      ⟨x⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one ⟨algebraMap E K x, hx⟩ (Subtype.ext ?_)
    simp [hx0]
  have := hloc
  obtain ⟨c, hc⟩ := (IsLocalHom.map_nonunit _ hunit).exists_right_inv
  have hc' : x⁻¹ * (c : E) = 1 := congrArg Subtype.val hc
  rw [inv_mul_eq_one₀ hx0] at hc'
  exact hxD (hc' ▸ c.2)

theorem w188272 {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a c : E) :
    (O.comap φ).valuation a = (O.comap φ).valuation c ↔ O.valuation (φ a) = O.valuation (φ c) := by
  rw [le_antisymm_iff, le_antisymm_iff, w637928, w637928]

theorem w295366 {p : ℕ} (D : Fin p → Derivation L K K) (u : Fin p → K) :
    v882934 D u = (∏ i, (u i)⁻¹) * v015178 D u := by
  unfold v882934 v015178
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      (Matrix.of fun a i => D a (u i)) * Matrix.diagonal fun i => (u i)⁻¹ := by
    ext a i
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

theorem w360397 {E : Type} [Field E] [Algebra L E] (p m : ℕ) (j : E) (τ : Fin p → E) :
    (PiTensorProduct.tprod E fun _ : Fin m => j • w172914 L p τ : w187923 L E p m) =
      j ^ m • (PiTensorProduct.tprod E fun _ : Fin m => w172914 L p τ : w187923 L E p m) := by
  rw [(PiTensorProduct.tprod E).map_smul_univ (fun _ => j) (fun _ => w172914 L p τ)]
  simp [Finset.prod_const]

theorem w375884 {E : IntermediateField L K} (X : v827334 L K) (μ : ValuationSubring K → ENNReal)
    (D : ValuationSubring E) (m a : ℕ) (ha : a ≤ m)
    (h : ∀ O e, w561641 X O → w731871 E O D e →
      (m : ENNReal) / (e * μ O) ≤ ((m - a : ℕ) : ENNReal)) :
    (a : ENNReal) + m / w260606 X μ E D ≤ m := by
  have hle : (m : ENNReal) / w260606 X μ E D ≤ ((m - a : ℕ) : ENNReal) := by
    unfold w260606
    rw [div_eq_mul_inv]
    simp_rw [ENNReal.inv_iInf, ENNReal.mul_iSup]
    refine iSup_le fun O => iSup_le fun e => iSup_le fun hO => ?_
    rw [← div_eq_mul_inv]
    exact h O e hO.1 hO.2
  calc (a : ENNReal) + m / w260606 X μ E D ≤ a + ((m - a : ℕ) : ENNReal) :=
        by gcongr
    _ = m := by rw [← Nat.cast_add, Nat.add_sub_cancel' ha]

theorem w221652 (w840653 : v342224) (X : v827334 L K) (Δ : w546665 X) (O : ValuationSubring K)
    (m e n' : ℕ) (G y x : K) (hP : w561641 X O) (π : K) (hπ : w812490 O π)
    (w173606 : O.valuation G = O.valuation π ^ (e * n')) (he0 : 0 < e) (hy0 : y ≠ 0)
    (w964395 : O.valuation G ^ Δ.level ≤ O.valuation y ^ m) (hx1 : O.valuation x < 1)
    (hyx : y = x ^ Δ.level ∨ ∃ j, Δ.w148481 O j x ∧ y = x ^ Δ.weight j) :
    (m : ENNReal) / (e * v700469 Δ O) ≤ n' := by
  have w378092 : Δ.level ≠ 0 := Δ.w124439.ne'
  obtain ⟨-, π₀, hπ₀⟩ := w840653 L K X O hP
  have w528902 : 0 < O.valuation π₀ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ₀.1.1)
  have w591162 : O.valuation π₀ < 1 := hπ₀.1.v277543
  rw [hπ.eq hπ₀.1] at w173606
  have w047251 : (0 : ℤ) < Δ.level := by exact_mod_cast Δ.w124439
  have w354342 : ∀ t : ℤ, O.valuation x = O.valuation π₀ ^ t → 0 < t := by
    intro t ht
    by_contra h
    rw [not_lt] at h
    have h' := (zpow_le_zpow_iff_right_of_lt_one₀ w528902 w591162).2 h
    rw [zpow_zero, ← ht] at h'
    exact absurd hx1 (not_lt.2 h')
  have e1 : O.valuation G ^ Δ.level = O.valuation π₀ ^ ((e * n' * Δ.level : ℕ) : ℤ) := by
    rw [w173606, ← pow_mul, zpow_natCast]
  rcases hyx with rfl | ⟨w403562, w610183, rfl⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow w378092)
    obtain ⟨t, ht⟩ := hπ₀.2 x hx0
    have w038255 := w354342 t ht
    have e2 : O.valuation (x ^ Δ.level) ^ m = O.valuation π₀ ^ (t * ((Δ.level * m : ℕ) : ℤ)) := by
      rw [map_pow, ht, zpow_mul, zpow_natCast, pow_mul]
    have h0 := w964395
    rw [e1, e2] at h0
    have h := (zpow_le_zpow_iff_right_of_lt_one₀ w528902 w591162).1 h0
    push_cast at h
    have hm : (m : ℤ) ≤ e * n' := by
      nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ t by omega)
        (show (0 : ℤ) ≤ Δ.level * m by positivity)]
    have hm' : m ≤ n' * e := by
      have : (m : ℤ) ≤ n' * e := by linarith
      exact_mod_cast this
    apply ENNReal.div_le_of_le_mul
    calc (m : ENNReal) ≤ ((n' * e : ℕ) : ENNReal) := by exact_mod_cast hm'
      _ = n' * (e * 1) := by push_cast; ring
      _ ≤ n' * (e * v700469 Δ O) := by
        gcongr
        unfold v700469
        exact le_sup_left
  · have w098827 : (Δ.level : ENNReal) / Δ.weight w403562 ≤ v700469 Δ O := by
      obtain ⟨b, l, hb, hvx, hmax⟩ := w610183
      unfold v700469
      refine le_sup_of_le_right (le_iSup₂_of_le w403562 ⟨b, hb, fun l' => ?_⟩ le_rfl)
      unfold w399135
      calc O.valuation (MvPolynomial.aeval X.x (Δ.eqn w403562 l') / X.x b ^ Δ.deg w403562)
          = O.valuation (MvPolynomial.aeval X.x (Δ.eqn w403562 l')) *
              (O.valuation (X.x b ^ Δ.deg w403562))⁻¹ := by
            rw [map_div₀, div_eq_mul_inv]
        _ ≤ O.valuation (MvPolynomial.aeval X.x (Δ.eqn w403562 l)) *
              (O.valuation (X.x b ^ Δ.deg w403562))⁻¹ :=
            mul_le_mul_left (hmax l') _
        _ = O.valuation x := by rw [hvx, map_div₀, div_eq_mul_inv]
        _ < 1 := hx1
    by_cases hw : Δ.weight w403562 = 0
    · have htop : v700469 Δ O = ⊤ := by
        rw [hw, Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast w378092)] at w098827
        exact top_le_iff.1 w098827
      rw [htop, ENNReal.mul_top (by exact_mod_cast he0.ne'), ENNReal.div_top]
      exact zero_le
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow hw)
    obtain ⟨t, ht⟩ := hπ₀.2 x hx0
    have w038255 := w354342 t ht
    have e2 : O.valuation (x ^ Δ.weight w403562) ^ m =
        O.valuation π₀ ^ (t * ((Δ.weight w403562 * m : ℕ) : ℤ)) := by
      rw [map_pow, ht, zpow_mul, zpow_natCast, pow_mul]
    have h0 := w964395
    rw [e1, e2] at h0
    have h := (zpow_le_zpow_iff_right_of_lt_one₀ w528902 w591162).1 h0
    push_cast at h
    have hmw : m * Δ.weight w403562 ≤ n' * e * Δ.level := by
      have : (m : ℤ) * Δ.weight w403562 ≤ n' * e * Δ.level := by
        nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ t by omega)
          (show (0 : ℤ) ≤ Δ.weight w403562 * m by positivity)]
      exact_mod_cast this
    apply ENNReal.div_le_of_le_mul
    calc (m : ENNReal) ≤ ((n' * e * Δ.level : ℕ) : ENNReal) / (Δ.weight w403562 : ENNReal) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hw))
            (Or.inl (ENNReal.natCast_ne_top _))]
          exact_mod_cast hmw
      _ = n' * (e * (Δ.level / Δ.weight w403562)) := by
          push_cast
          rw [mul_div_assoc, mul_assoc]
      _ ≤ n' * (e * v700469 Δ O) := by gcongr

theorem v233583 [CharZero L] (w840653 : v342224) (w696288 : v887503) (hLog : w651519) (X : v827334 L K)
    (Δ : w546665 X) (p m : ℕ) (E : IntermediateField L K) (τ : Fin p → E)
    (f : Fin (p + 1) → E) (i : Fin (p + 1)) (hτ : IsTranscendenceBasis L τ)
    (w132905 : Fin p → Derivation L K K) (w188932 : ∀ a i, w132905 a (τ i : K) = if a = i then 1 else 0)
    (O : ValuationSubring K) (u : E) (hu : v454792 (O.comap (algebraMap E K)) u)
    (hO : ∃ (w : Fin p → K) (y : K),
      (∀ i, w i ∈ IntermediateField.adjoin L
        (Set.range (fun a => (τ a : K)) ∪ Set.range fun i => (f i : K))) ∧
      v882934 w132905 w ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, ((f i : K) / v882934 w132905 w ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (w i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧
          (y = x ^ Δ.level ∨ ∃ j, Δ.w148481 O j x ∧ y = x ^ Δ.weight j))) :
    ∃ k ≤ m, w818004 L p m (O.comap (algebraMap E K) : Set E)
        (u ^ (m - k) • v440608 L m τ (f i)) ∧
      ∀ e, w561641 X O → w731871 E O (O.comap (algebraMap E K)) e →
        (m : ENNReal) / (e * v700469 Δ O) ≤ k := by
  set D := O.comap (algebraMap E K) with w527052
  have hu0 : u ≠ 0 := hu.1.1
  have hR1 : ∀ (w : Fin p → E) (c : E) (k : ℕ), (∀ a, w a ≠ 0) → k ≤ m →
      D.valuation c ≤ D.valuation u ^ k →
      w818004 L p m (D : Set E) (u ^ (m - k) • v440608 L m w (c / (∏ a, w a) ^ m)) := by
    intro w c k hw hk hc
    have h := hLog L E p m D u (u ^ (m - k) * c) w hu hw (by
      rw [map_mul, map_pow]
      calc D.valuation u ^ (m - k) * D.valuation c
          ≤ D.valuation u ^ (m - k) * D.valuation u ^ k := mul_le_mul_right hc _
        _ = D.valuation u ^ m := by rw [← pow_add, Nat.sub_add_cancel hk])
    unfold v440608 at h ⊢
    rwa [smul_smul, ← mul_div_assoc]
  obtain ⟨w, y, w409719, w083319, hy0, hg, w869464⟩ := hO
  have w105981 : ∀ a, w a ∈ E := by
    have hle : IntermediateField.adjoin L
        (Set.range (fun a => (τ a : K)) ∪ Set.range fun i => (f i : K)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact (τ a).2
      · exact (f a).2
    exact fun a => hle (w409719 a)
  let w278660 : Fin p → E := fun a => ⟨w a, w105981 a⟩
  obtain ⟨j, w333555, w346771⟩ := w696288 L K E p τ w278660 hτ
  have w146161 : v015178 w132905 (fun a => (τ a : K)) = 1 := by
    unfold v015178
    have h : (Matrix.of fun a b => w132905 a (τ b : K)) = 1 := by
      ext a b
      simp [w188932, Matrix.one_apply]
    rw [h, Matrix.det_one]
  have w513829 : v882934 w132905 w = (∏ a, (w a)⁻¹) * (j : K) := by
    have h := w346771 w132905
    rw [w146161, mul_one] at h
    rw [w295366, ← h]
  have w034449 : (∏ a, (w a)⁻¹) ≠ 0 ∧ (j : K) ≠ 0 := by
    rw [w513829] at w083319
    exact mul_ne_zero_iff.1 w083319
  have hw0 : ∀ a, w a ≠ 0 := fun a h =>
    Finset.prod_ne_zero_iff.1 w034449.1 a (Finset.mem_univ a) (by rw [h, inv_zero])
  have w997991 : ∀ a, w278660 a ≠ 0 := fun a h => hw0 a (by
    have h' := congrArg (fun t : E => (t : K)) h
    simpa [w278660] using h')
  have hj0 : j ≠ 0 := fun h => w034449.2 (by simp [h])
  have w673516 : (∏ a, w a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hw0 a
  have w969072 : (∏ a, w278660 a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => w997991 a
  set g : E := f i * (∏ a, w278660 a) ^ m / j ^ m with w697879
  have hcoe : (((∏ a, w278660 a : E)) : K) = ∏ a, w a := by
    rw [← IntermediateField.algebraMap_apply, map_prod]
    rfl
  have w333139 : ((g : E) : K) = (f i : K) / v882934 w132905 w ^ m := by
    rw [w513829, Finset.prod_inv_distrib, w697879, IntermediateField.coe_div, IntermediateField.coe_mul,
      IntermediateField.coe_pow, IntermediateField.coe_pow, hcoe]
    have w706711 : (j : K) ≠ 0 := w034449.2
    rw [inv_mul_eq_div, div_pow]
    field_simp
  have hη : v440608 L m τ (f i) = v440608 L m w278660 (g / (∏ a, w278660 a) ^ m) := by
    unfold v440608
    rw [w333555, w360397, smul_smul]
    congr 1
    rw [w697879]
    field_simp
  have w961853 : ∀ {z : K}, z ≠ 0 → O.valuation z ≠ 0 := fun h => (Valuation.ne_zero_iff _).2 h
  have w964395 : O.valuation (g : K) ^ Δ.level ≤ O.valuation y ^ m := by
    have h := (O.valuation_le_one_iff _).2 (hg i)
    rw [← w333139, map_div₀, map_pow, map_pow] at h
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ (w961853 hy0)))).1 h
  have w378092 : Δ.level ≠ 0 := Δ.w124439.ne'
  have hy1 : O.valuation y ≤ 1 := by
    rcases w869464 with ⟨-, rfl⟩ | ⟨x, hx1, rfl | ⟨w403562, -, rfl⟩⟩
    · exact (map_one _).le
    · rw [map_pow]; exact pow_le_one' hx1.le _
    · rw [map_pow]; exact pow_le_one' hx1.le _
  have hg1 : O.valuation (g : K) ≤ 1 := (pow_le_one_iff w378092).1 (w964395.trans (pow_le_one' hy1 m))
  have w003901 : (O.comap (algebraMap E K)).valuation g ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
      ← O.valuation_le_one_iff]
    exact hg1
  have w367314 : ∀ e, w561641 X O → w731871 E O (O.comap (algebraMap E K)) e →
      (m : ENNReal) / (e * v700469 Δ O) ≤ m := by
    intro e _ he
    apply ENNReal.div_le_of_le_mul
    have h1 : (1 : ENNReal) ≤ e * v700469 Δ O :=
      one_le_mul (by exact_mod_cast he.v585129) (by unfold v700469; exact le_sup_left)
    calc (m : ENNReal) = m * 1 := (mul_one _).symm
      _ ≤ m * (e * v700469 Δ O) := mul_le_mul_right h1 _
  rcases w869464 with ⟨hunit, -⟩ | ⟨x, hx1, hyx⟩
  · have w447543 : O.valuation (algebraMap E K (∏ a, w278660 a)) = 1 := by
      rw [IntermediateField.algebraMap_apply, hcoe, map_prod]
      simp [hunit]
    refine ⟨m, le_rfl, ?_, w367314⟩
    rw [Nat.sub_self, pow_zero, one_smul, hη]
    refine ⟨1, fun _ => g / (∏ a, w278660 a) ^ m, fun _ _ => w278660, fun _ => ?_, fun _ _ a => ?_, ?_⟩
    · rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
      simp only [map_div₀, map_pow, w447543, one_pow, div_one]
      rw [IntermediateField.algebraMap_apply]
      exact hg1
    · rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
      exact (hunit a).le
    · simp [v440608]
  · by_cases hg0 : g = 0
    · refine ⟨m, le_rfl, ?_, w367314⟩
      rw [hη]
      exact hR1 w278660 g m w997991 le_rfl (by rw [hg0, map_zero]; exact zero_le)
    obtain ⟨n, hn⟩ := hu.2 g hg0
    have hu1 : D.valuation u < 1 := hu.1.v277543
    have w075072 : 0 < D.valuation u := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
    have w143865 : 0 ≤ n := (zpow_le_one_iff_right_of_lt_one₀ w075072 hu1).1 (hn ▸ w003901)
    obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le w143865
    rw [zpow_natCast] at hn
    refine ⟨min m n', min_le_left _ _, ?_, ?_⟩
    · rw [hη]
      exact hR1 w278660 g _ w997991 (min_le_left _ _)
        (hn ▸ pow_le_pow_right_of_le_one' hu1.le (min_le_right _ _))
    intro e hP he
    have w657564 := w367314 e hP he
    have he0 := he.v585129
    obtain ⟨-, π, u', hπ, hu', w806057⟩ := he
    have h1 : O.valuation (algebraMap E K g) = O.valuation (algebraMap E K (u' ^ n')) :=
      (w188272 _ O g (u' ^ n')).1 (by rw [← w527052, hn, map_pow, hu.1.eq hu'])
    have w173606 : O.valuation (g : K) = O.valuation π ^ (e * n') := by
      calc O.valuation (g : K) = O.valuation (algebraMap E K g) := rfl
        _ = O.valuation (algebraMap E K (u' ^ n')) := h1
        _ = O.valuation (u' : K) ^ n' := by rw [map_pow, map_pow]; rfl
        _ = _ := by rw [w806057, ← pow_mul]
    rcases le_total m n' with h | h
    · rw [min_eq_left h]
      exact w657564
    · rw [min_eq_right h]
      exact w221652 w840653 X Δ O m e n' (g : K) y x hP π hπ w173606 he0 hy0 w964395 hx1 hyx

end w857124

open w857124 in
theorem w857124 : w789314 := by
  intro w544230 w840653 w696288 hLog L K _ _ _ _ X Δ p m E Y τ f hE hF i D hD
  classical
  obtain ⟨w114902, u, hu⟩ := w840653 L E Y D hD
  obtain ⟨hind, -, w132905, w188932, hO⟩ :=
    w544230 L K X Δ p m (fun a => (τ a : K)) (fun i => (f i : K)) hF
  have hτ : IsTranscendenceBasis L τ := by
    obtain ⟨s, hs⟩ := hE
    have w269058 : AlgebraicIndependent L τ :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom L E K) hind
    exact w269058.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have w036682 : ∀ O : ValuationSubring K, O.comap (algebraMap E K) = D → ∃ k ≤ m,
      w818004 L p m (D : Set E) (u ^ (m - k) • v440608 L m τ (f i)) ∧
      ∀ e, w561641 X O → w731871 E O D e →
        (m : ENNReal) / (e * v700469 Δ O) ≤ k := by
    intro O w200351
    have w820497 : ∀ a : L, algebraMap L K a ∈ O := fun a => by
      have h := w114902 a
      rw [← w200351, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at h
      exact h
    subst w200351
    exact v233583 w840653 w696288 hLog X Δ p m E τ f i hτ w132905 w188932 O u hu (hO O w820497)
  obtain ⟨w848696, w474133⟩ := w141057 D
  have hex : ∃ a, w818004 L p m (D : Set E) (u ^ a • v440608 L m τ (f i)) := by
    obtain ⟨k, -, hk, -⟩ := w036682 w848696 w474133
    exact ⟨_, hk⟩
  have hbound : ∀ O : ValuationSubring K, O.comap (algebraMap E K) = D → ∃ k,
      Nat.find hex + k ≤ m ∧ ∀ e, w561641 X O → w731871 E O D e →
        (m : ENNReal) / (e * v700469 Δ O) ≤ k := by
    intro O hO
    obtain ⟨k, w815056, hk, w700477⟩ := w036682 O hO
    have h1 : Nat.find hex ≤ m - k := Nat.find_min' hex hk
    exact ⟨k, by omega, w700477⟩
  obtain ⟨k₀, hk₀, -⟩ := hbound w848696 w474133
  refine ⟨u, Nat.find hex, hu.1, w375884 X _ D m _ (by omega) fun O e hP he => ?_,
    Nat.find_spec hex⟩
  obtain ⟨k, hk, w700477⟩ := hbound O he.1
  exact (w700477 e hP he).trans (Nat.cast_le.2 (by omega))

end w439130.w633140
