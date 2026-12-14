import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w337819

theorem w413921 {F : Type} [Field F] (a : F) :
    LaurentSeries.derivative F (algebraMap F F⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, w752861]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_one, Nat.cast_one,
    Ring.choose_one_right]
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rcases eq_or_ne n (-1) with rfl | h1
    · simp
    · have h2 : n + 1 ≠ 0 := by omega
      have h3 : n + 1 ≠ 1 := by omega
      simp [h0, h2, h3]

def v671116 {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (w109557 : Derivation F L M) : Derivation ℤ L M where
  toFun := w109557
  map_add' := w109557.map_add
  map_smul' n x := by
    simp only [RingHom.id_apply]
    have h1 := int_smul_eq_zsmul (inferInstance : Module ℤ M) n (w109557 x)
    exact (map_zsmul w109557 n x).trans h1.symm
  map_one_eq_zero' := w109557.map_one_eq_zero
  leibniz' := w109557.leibniz

theorem w064268 {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (w109557 : Derivation F L M) (f : L) :
    v671116 w109557 f = w109557 f := rfl

theorem w436431 {F : Type} [Field F] {Y W : F⸨X⸩} {b c : F} (hY : Y.order = 0)
    (hb : Y.coeff 0 = b) (w055743 : b ≠ 0) (hW : W.order = 0) (hc : W.coeff 0 = c) (hc0 : c ≠ 0) :
    (Y * W).order = 0 ∧ (Y * W).coeff 0 = b * c := by
  have w597482 : Y ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hb; exact w055743 hb.symm
  have w547309 : W ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hc; exact hc0 hc.symm
  refine ⟨by rw [HahnSeries.order_mul w597482 w547309, hY, hW, add_zero], ?_⟩
  have := HahnSeries.coeff_mul_order_add_order Y W
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hY, hW, add_zero] at this
  rw [this, hb, hc]

theorem w810550 {F : Type} [Field F] (c : F) {Z : F⸨X⸩} {z : F} (w512847 : Z.order = 0)
    (hz : Z.coeff 0 = z) (w333658 : z ≠ 0) : (algebraMap F F⸨X⸩ c / Z).coeff 0 = c / z := by
  have w019127 : Z ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hz; exact w333658 hz.symm
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hC : algebraMap F F⸨X⸩ c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have w774880 : algebraMap F F⸨X⸩ c / Z * Z = algebraMap F F⸨X⸩ c := div_mul_cancel₀ _ w019127
  have w190203 : algebraMap F F⸨X⸩ c / Z ≠ 0 := div_ne_zero hC w019127
  have w472461 : (algebraMap F F⸨X⸩ c / Z).order = 0 := by
    have h1 := HahnSeries.order_mul w190203 w019127
    rw [w774880, w512847, add_zero, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at h1
    rw [LaurentSeries.algebraMap_apply]
    exact h1.symm
  have h2 := HahnSeries.coeff_mul_order_add_order (algebraMap F F⸨X⸩ c / Z) Z
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, w472461, w512847, hz, add_zero, w774880] at h2
  have h3 : (algebraMap F F⸨X⸩ c).coeff 0 = c := by simp [LaurentSeries.algebraMap_apply]
  rw [h3] at h2
  rw [eq_div_iff w333658, ← h2]

theorem w382364 {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} {θ : F⸨X⸩} (c : F)
    (h : w183589 1 A θ) : w183589 1 A (algebraMap F F⸨X⸩ c * θ) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      h.1 n hn, smul_zero]
  · have := Submodule.smul_mem _ (algebraMap F A c) h.2
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem w573633 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) (z : ℤ) :
    v (z : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq v]
  have := FinitePlace.norm_le_one F v.maximalIdeal (z : 𝓞 F)
  simpa using this

theorem w130503 {m1 w066881 : ℝ≥0∞} (h1 : m1 < ⊤) (h2 : w066881 < ⊤) :
    ∃ s : ℕ, 0 < s ∧ 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m1) ≤ 1 ∧
      16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * w066881) ≤ 1 := by
  have t : ∀ m : ℝ≥0∞, m < ⊤ → ∀ᶠ s : ℕ in atTop, 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m) ≤ 1 := by
    intro m hm
    have h0 : Tendsto (fun s : ℕ => ((s ^ 2 : ℕ) : ℝ≥0∞)⁻¹) atTop (nhds 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    have h3 : Tendsto (fun s : ℕ => 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m)) atTop (nhds 0) := by
      have := ENNReal.Tendsto.const_mul (a := 16) (ENNReal.Tendsto.mul_const h0 (Or.inr hm.ne))
        (Or.inr ENNReal.ofNat_ne_top)
      simp only [zero_mul, mul_zero] at this
      refine this.congr fun s => ?_
      simp [Nat.cast_pow, ENNReal.inv_pow]
    exact (h3.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  obtain ⟨s, ⟨hs1, w344415⟩, hs0⟩ := (((t m1 h1).and (t w066881 h2)).and (eventually_gt_atTop 0)).exists
  exact ⟨s, hs0, hs1, w344415⟩

theorem w412275 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (loc : w865998) (g : ℕ) (j : K →ₐ[F] F⸨X⸩) (hgen : w782387 F K g)
    (ht : ∃ t, (j t).order = 1) (w109557 : Derivation F F⸨X⸩ F⸨X⸩)
    (hD0 : ∀ f, w109557 f = LaurentSeries.derivative F f) (s : Set K) (f x : K) (hx : w109557 (j x) = 1)
    (h : ∀ (M : Type) [AddCommGroup M] [Module K M] (D : Derivation ℤ K M)
      (O : ValuationSubring K), w678714 O D s (f • D x)) :
    w183589 1 (w801563 j) (j f) := by
  let _ : Algebra K F⸨X⸩ := (j : K →+* F⸨X⸩).toAlgebra
  let D : Derivation ℤ K F⸨X⸩ :=
    { toFun := fun u => w109557 (j u)
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun n u => by
        simp only [RingHom.id_apply]
        rw [map_zsmul j n u, map_zsmul w109557 n (j u)]
      map_one_eq_zero' := by
        show w109557 (j 1) = 0
        rw [map_one]
        exact w109557.map_one_eq_zero
      leibniz' := fun a b => by
        show w109557 (j (a * b)) = a • w109557 (j b) + b • w109557 (j a)
        rw [map_mul, w109557.leibniz]
        rfl }
  have hD : ∀ u, D u = w109557 (j u) := fun u => rfl
  refine loc F K g j hgen ht (j f) fun O _ => ?_
  have hm := h F⸨X⸩ D O
  have e : f • D x = j f := by
    rw [hD, hx, Algebra.smul_def, mul_one]
    rfl
  rw [w678714, e] at hm
  refine AddSubgroup.closure_mono ?_ hm
  rintro m ⟨a, ha, u, hu, -, rfl⟩
  refine ⟨a, ha, u, hu, ?_⟩
  rw [Algebra.smul_def, hD, hD0]
  rfl

theorem w418201 {A B : Type} [Ring A] [Ring B] (f : A →+* B) (x : A) (p : ℤ[X]) :
    f (aeval x p) = aeval (f x) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

end w337819

theorem w485341 : w687739 := by
  intro w512925 loc w418405 w309038 law two w267368 w422378 w690221 n r α β B hn hFH
  obtain ⟨N, hN, w641150⟩ := w690221 n hn
  obtain ⟨R, hR, w217862⟩ := w422378 n hn
  obtain ⟨N', hN', hsep⟩ := w267368 n hn
  have w984042 := (hsep ℂ (by exact_mod_cast hN')).2
  rw [Polynomial.map_mul] at w984042
  have w808103 := w984042.of_mul_left
  have w717103 : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom ℂ)).natDegree = 3 := by
    have : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom ℂ)) = X ^ 3 - C 2 := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
      rw [← map_ofNat C 2]
    rw [this, Polynomial.natDegree_X_pow_sub_C]
  have hm1 := law.2 _ w808103 w717103.ge
  have w304552 := law.2 _ w984042 (by
    rw [Polynomial.natDegree_mul w808103.ne_zero w984042.of_mul_right.ne_zero]
    omega)
  obtain ⟨s, hs0, hs1, w344415⟩ := w337819.w130503 hm1 w304552
  set M : ℤ := N * (small (n + 1) : ℤ) with w357003
  have hM : M ≠ 0 := mul_ne_zero hN (by exact_mod_cast (Nat.factorial_pos _).ne')
  refine ⟨|α| * r * Real.log |(M : ℝ)| + B + r * Real.log R + r * Real.log s, ?_⟩
  intro F _ _ a b c hr hb hc hab hac
  obtain ⟨K, _, _, x, y, w, j, hy2, w503105, w403120, w462557, w644113, hgen, w418967⟩ :=
    w641150 F a b c hb hc hab hac
  obtain ⟨S, hS, hS0, hS1⟩ := w512925.w360184 F M hM
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap F K a, by
    rw [map_sub, w403120.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨hpc, w751357⟩ := w512925.w776098 F K (n + 1) j (Nat.succ_pos n) hgen ht
  have w613251 : ∀ v ∉ S, w060234 (n + 1) (w801563 j) v.1 := by
    intro v w573381
    have h1 := hS v w573381
    have hN1 := w337819.w573633 v N
    have hs1 := w337819.w573633 v (small (n + 1) : ℤ)
    rw [w357003, Int.cast_mul, map_mul] at h1
    have w595136 : 0 ≤ v N := apply_nonneg _ _
    have hs0 : 0 ≤ v ((small (n + 1) : ℤ) : F) := apply_nonneg _ _
    have e1 : v (N : F) = 1 := by nlinarith
    have e2 : v ((small (n + 1) : ℤ) : F) = 1 := by nlinarith
    exact w751357 v (by exact_mod_cast e2) (w418967 v e1)
  have hle := hFH F F hr (w801563 j) S hpc w613251 1 one_pos
  simp only [Module.finrank_self, Nat.cast_one, one_mul] at hle
  obtain ⟨w109557, hD0⟩ := w512925.leibniz F
  have w252782 : w109557 (j x) = 1 := by rw [hD0, w403120.1, w337819.w413921]
  have hyw := w337819.w436431 w403120.2.1 w403120.2.2.1 w403120.2.2.2 w462557.2.1 w462557.2.2.1 w462557.2.2.2
  have w597482 : j y ≠ 0 := by
    intro h0
    have := w403120.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hb this.symm
  have w547309 : j w ≠ 0 := by
    intro h0
    have := w462557.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hc this.symm
  have w574872 : j y ^ 2 = j x ^ 3 - 2 := by rw [← map_pow, hy2, map_sub, map_pow, map_ofNat]
  have w358833 : y * w ≠ 0 := by
    intro h0
    apply mul_ne_zero w597482 w547309
    rw [← map_mul, h0, map_zero]
  have w660186 : ∀ f : K, j f ∈ Subfield.closure (w801563 j : Set F⸨X⸩) := by
    intro f
    obtain ⟨e, he0, he, hef⟩ := (w512925.w658876 F K (n + 1) j hgen ht).2.2 f
    have h1 : j e ∈ w801563 j := Algebra.subset_adjoin ⟨e, he, rfl⟩
    have h2 : j (e * f) ∈ w801563 j := Algebra.subset_adjoin ⟨e * f, hef, rfl⟩
    have w862095 : j e ≠ 0 := (_root_.map_ne_zero j).mpr he0
    have : j f = j (e * f) / j e := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have w005232 : Subfield.closure {j x, j y, j w} ≤ Subfield.closure (w801563 j : Set F⸨X⸩) := by
    rw [Subfield.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    exacts [w660186 x, w660186 y, w660186 w]
  set θ := j ((R : K) / (y * w)) with hθ
  set θ' := j ((R : K) / y) with w425588
  have w918553 : θ = (R : F⸨X⸩) / (j y * j w) := by rw [hθ, map_div₀, map_natCast, map_mul]
  have w079776 : θ' = (R : F⸨X⸩) / j y := by rw [w425588, map_div₀, map_natCast]
  have w965683 : θ.coeff 0 = R / (b * c) := by
    rw [w918553, ← map_natCast (algebraMap F F⸨X⸩) R]
    exact w337819.w810550 _ hyw.1 hyw.2 (mul_ne_zero hb hc)
  have w131870 : θ'.coeff 0 = R * c / (b * c) := by
    rw [w079776, ← map_natCast (algebraMap F F⸨X⸩) R,
      w337819.w810550 _ w403120.2.1 w403120.2.2.1 w403120.2.2.2]
    field_simp
  have w887791 : w183589 1 (w801563 j) θ :=
    w337819.w412275 loc (n + 1) j hgen ht w109557 hD0 {x, y, w} _ x w252782
      fun M _ _ D O => (w217862 K M D O x y w w358833 hy2 w503105).2
  have w317408 : w183589 1 (w801563 j) θ' :=
    w337819.w412275 loc (n + 1) j hgen ht w109557 hD0 {x, y, w} _ x w252782
      fun M _ _ D O => (w217862 K M D O x y w w358833 hy2 w503105).1
  have hint : ∀ v : FinitePlace F, w947869 1 (w801563 j) θ v.1 ∧
      w947869 1 (w801563 j) θ' v.1 := by
    intro v
    have hs' := fun O => w217862 F⸨X⸩ F⸨X⸩ (w337819.v671116 w109557) O (j x) (j y) (j w)
      (mul_ne_zero w597482 w547309) w574872 (by
        rw [← map_pow, w503105]
        exact w337819.w418201 (j : K →+* F⸨X⸩) x (v248312 n))
    refine ⟨fun O _ => ?_, fun O _ => ?_⟩
    · obtain ⟨u, hu, w107972⟩ := w418405 F⸨X⸩ (w337819.v671116 w109557) O _ _ (hs' O).2
      refine ⟨u, w005232 hu, ?_⟩
      rw [w337819.w064268, w337819.w064268, w252782, smul_eq_mul, mul_one,
        hD0] at w107972
      rw [pow_one, w918553]
      exact w107972
    · obtain ⟨u, hu, w107972⟩ := w418405 F⸨X⸩ (w337819.v671116 w109557) O _ _ (hs' O).1
      refine ⟨u, w005232 hu, ?_⟩
      rw [w337819.w064268, w337819.w064268, w252782, smul_eq_mul, mul_one,
        hD0] at w107972
      rw [pow_one, w079776]
      exact w107972
  set k : F := (s : F)⁻¹ with hk
  have hsF : (s : F) ≠ 0 := by exact_mod_cast hs0.ne'
  have w845738 : (R : F) ≠ 0 := by exact_mod_cast hR
  have w365658 : (R : F⸨X⸩) ≠ 0 := by
    rw [← map_natCast (algebraMap F F⸨X⸩)]
    exact (_root_.map_ne_zero _).2 w845738
  have w417284 : y ^ 2 = aeval x ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom F)) := by
    rw [hy2, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, map_sub, map_pow,
      Polynomial.aeval_X, map_ofNat]
  have w688451 : (y * w) ^ 2 = aeval x (((X ^ 3 - 2) * v248312 n : ℤ[X]).map (Int.castRingHom F)) := by
    rw [mul_pow, hy2, w503105, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, map_mul, map_sub,
      map_pow, Polynomial.aeval_X, map_ofNat]
  have w043288 : w115927 j x (y * w) a (b * c) :=
    ⟨w403120.1, by rw [map_mul]; exact hyw.1, by rw [map_mul]; exact hyw.2, mul_ne_zero hb hc⟩
  have hj1 : j (aeval x (C k) / y) = algebraMap F F⸨X⸩ (k / R) * θ' := by
    rw [w079776, map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_div₀ (algebraMap F F⸨X⸩),
      map_natCast]
    field_simp
  have hj2 : j (aeval x (C k) / (y * w)) = algebraMap F F⸨X⸩ (k / R) * θ := by
    rw [w918553, map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_div₀ (algebraMap F F⸨X⸩),
      map_natCast, map_mul]
    field_simp
  have w387727 : (j (aeval x (C k) / y)).coeff 0 = k / b := by
    rw [map_div₀, Polynomial.aeval_C, AlgHom.commutes]
    exact w337819.w810550 k w403120.2.1 w403120.2.2.1 hb
  have w527486 : (j (aeval x (C k) / (y * w))).coeff 0 = k / (b * c) := by
    rw [map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_mul]
    exact w337819.w810550 k hyw.1 hyw.2 (mul_ne_zero hb hc)
  let η : InfinitePlace F → F⸨X⸩ := fun v =>
    if 1 ≤ v c then j (aeval x (C k) / y) else j (aeval x (C k) / (y * w))
  have hη : ∀ v, w183589 1 (w801563 j) (η v) ∧ (η v).coeff 0 ≠ 0 ∧
      ∀ σ, InfinitePlace.mk σ = v → w681354 1 (w801563 j) (η v) σ := by
    intro v
    by_cases w573381 : 1 ≤ v c
    · simp only [η, w573381, ↓reduceIte]
      refine ⟨by rw [hj1]; exact w337819.w382364 _ w317408,
        by rw [w387727]; exact div_ne_zero (inv_ne_zero hsF) hb, fun σ _ => ?_⟩
      refine w309038 F K (n + 1) _ (C k) x y a b j σ hgen w403120 w417284 ?_
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have w841737 : ‖(s : ℂ)‖ₑ = (s : ℝ≥0∞) := by
        rw [enorm_eq_nnnorm, Complex.nnnorm_natCast, ENNReal.coe_natCast]
      rw [w644113, Polynomial.map_C, hk, map_inv₀, map_natCast, Polynomial.map_map,
        RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ), ← mul_one (C _),
        law.1 _ _ _ (inv_ne_zero hs'), enorm_inv hs', w841737]
      convert hs1 using 2
      norm_num
    · simp only [η, w573381, ↓reduceIte]
      refine ⟨by rw [hj2]; exact w337819.w382364 _ w887791,
        by rw [w527486]; exact div_ne_zero (inv_ne_zero hsF) (mul_ne_zero hb hc), fun σ _ => ?_⟩
      refine w309038 F K (n + 1) _ (C k) x (y * w) a (b * c) j σ hgen w043288 w688451 ?_
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have w841737 : ‖(s : ℂ)‖ₑ = (s : ℝ≥0∞) := by
        rw [enorm_eq_nnnorm, Complex.nnnorm_natCast, ENNReal.coe_natCast]
      rw [w644113, Polynomial.map_C, hk, map_inv₀, map_natCast, Polynomial.map_map,
        RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ), ← mul_one (C _),
        law.1 _ _ _ (inv_ne_zero hs'), enorm_inv hs', w841737, Polynomial.map_mul]
      convert w344415 using 2
      norm_num
  have key := two F (w801563 j) η θ θ' (b * c) c R _ (mul_ne_zero hb hc) hR hη w887791 w317408
    w965683 w131870 (fun v => ⟨fun _ => (hint v).1, (hint v).2⟩) hle
  have w048101 : (0 : ℝ) < s := by exact_mod_cast hs0
  have w220495 : ∀ v : InfinitePlace F,
      Real.log (v ((η v).coeff 0 * (b * c))) - log⁺ (v c) = -Real.log s := by
    intro v
    have hvs : v (s : F) = s := InfinitePlace.map_natCast v s
    have hvc : 0 < v c := InfinitePlace.pos_iff.2 hc
    by_cases w573381 : 1 ≤ v c
    · simp only [η, w573381, ↓reduceIte]
      rw [w387727, Real.posLog_eq_log (by rw [abs_of_pos hvc]; exact w573381)]
      have : k / b * (b * c) = k * c := by field_simp
      rw [this, map_mul, hk, map_inv₀, hvs, Real.log_mul (inv_ne_zero w048101.ne') hvc.ne',
        Real.log_inv]
      ring
    · simp only [η, w573381, ↓reduceIte]
      rw [w527486, (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_pos hvc]; exact (not_le.1 w573381).le)]
      have : k / (b * c) * (b * c) = k := by field_simp
      rw [this, hk, map_inv₀, hvs, Real.log_inv]
      ring
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) *
      (Real.log (v ((η v).coeff 0 * (b * c))) - log⁺ (v c)) = -(finrank ℚ F * Real.log s) := by
    simp_rw [w220495]
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  rw [hsum] at key
  have hd : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have w633280 : 0 ≤ Real.log R := Real.log_natCast_nonneg R
  have hls : 0 ≤ Real.log s := Real.log_natCast_nonneg s
  have w104236 : 0 ≤ Real.log |(M : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hM
  have h1 : α * w563039 (S : Set (FinitePlace F)) ≤ |α| * r * Real.log |(M : ℝ)| := by
    calc α * w563039 (S : Set (FinitePlace F))
        ≤ |α| * w563039 (S : Set (FinitePlace F)) :=
          mul_le_mul_of_nonneg_right (le_abs_self α) hS0
      _ ≤ |α| * (finrank ℚ F * Real.log |(M : ℝ)|) :=
          mul_le_mul_of_nonneg_left hS1 (abs_nonneg α)
      _ ≤ |α| * (r * Real.log |(M : ℝ)|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd w104236) (abs_nonneg α)
      _ = |α| * r * Real.log |(M : ℝ)| := by ring
  have h2 : (finrank ℚ F : ℝ) * Real.log R ≤ r * Real.log R := mul_le_mul_of_nonneg_right hd w633280
  have h3 : (finrank ℚ F : ℝ) * Real.log s ≤ r * Real.log s := mul_le_mul_of_nonneg_right hd hls
  linarith

end w439130.w705092.w113691
