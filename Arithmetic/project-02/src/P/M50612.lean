import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w822408

def v952775 {R : Type} [CommRing R] (t x y : R) : R :=
  (5 * t ^ 2 - 6 * t + 5) * x ^ 4 - (18 * t ^ 2 - 12 * t + 2) * x ^ 3 +
    (27 * t ^ 2 - 18 * t + 3) * x ^ 2 - (20 * t ^ 2 - 12 * t) * x + 6 * t ^ 2 -
      ((2 * t - 2) * x - 2 * t) * y

def den {R : Type} [CommRing R] (t x : R) : R := (t - 3) ^ 2 * x ^ 4

theorem w673644 {K : Type} [Field K] (t x y : K) : v738330 t x y = v952775 t x y / den t x := rfl

theorem v259818 {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (t x y : R) :
    φ (v952775 t x y) = v952775 (φ t) (φ x) (φ y) := by
  simp only [v952775, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem v454000 {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (t x : R) :
    φ (den t x) = den (φ t) (φ x) := by
  simp only [den, map_sub, map_mul, map_pow, map_ofNat]

theorem w187608 (κ : Type) [Field κ] (t : ℕ) :
    (v220501 (t : ℤ)).map (Int.castRingHom κ) = v220501 (t : κ) := by
  simp [v220501]

theorem v872794 {k : Type} [Field k] (q : PowerSeries k) (n : ℤ) (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, rfl⟩
  simp at hn
  omega

theorem v925346 {k : Type} [Field k] (q : PowerSeries k) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff 0 = PowerSeries.constantCoeff q := by
  have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) q 0
  simp only [Nat.cast_zero] at h0
  rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem v956486 {k : Type} [Field k] (q : PowerSeries k)
    (hq : PowerSeries.constantCoeff q ≠ 0) : (HahnSeries.ofPowerSeries ℤ k q).order = 0 := by
  have h0 : (HahnSeries.ofPowerSeries ℤ k q).coeff 0 ≠ 0 := by rw [v925346]; exact hq
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  by_contra hlt
  rw [not_le] at hlt
  have h1 := v872794 q _ hlt
  rw [HahnSeries.coeff_order_eq_zero] at h1
  exact h0 (by rw [h1]; rfl)

theorem w930249 {K : Type} [Field K] [Algebra ℚ K] (t : ℕ) (x y : K) (a b : ℚ)
    (j : K →ₐ[ℚ] ℚ⸨X⸩) (h : w115927 j x y a b) (hd : den (t : ℚ) a ≠ 0)
    (hn : v952775 (t : ℚ) a b ≠ 0) :
    (j (v738330 (algebraMap ℚ K t) x y)).order = 0 ∧
      (j (v738330 (algebraMap ℚ K t) x y)).coeff 0 = v952775 (t : ℚ) a b / den (t : ℚ) a := by
  obtain ⟨hx, hy0, hyb, hb⟩ := h
  set ι := HahnSeries.ofPowerSeries ℤ ℚ
  set w := (j y).powerSeriesPart with hw
  have hwy : ι w = j y := by
    rw [hw, LaurentSeries.ofPowerSeries_powerSeriesPart, hy0, neg_zero, HahnSeries.single_zero_one,
      one_mul]
  have hw0 : PowerSeries.constantCoeff w = b := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw, LaurentSeries.powerSeriesPart_coeff,
      hy0]
    simpa using hyb
  have hxs : j x = ι (PowerSeries.C a + PowerSeries.X) := by
    rw [hx, map_add, HahnSeries.ofPowerSeries_X]
    rfl
  have w082701 : j (algebraMap ℚ K t) = ι (t : PowerSeries ℚ) := by
    simp only [map_natCast]
  have hc0 : PowerSeries.constantCoeff (PowerSeries.C a + PowerSeries.X) = a := by simp
  set P := v952775 (t : PowerSeries ℚ) (PowerSeries.C a + PowerSeries.X) w
  set Q := den (t : PowerSeries ℚ) (PowerSeries.C a + PowerSeries.X)
  have hP : PowerSeries.constantCoeff P = v952775 (t : ℚ) a b := by
    rw [v259818, map_natCast, hc0, hw0]
  have hQ : PowerSeries.constantCoeff Q = den (t : ℚ) a := by
    rw [v454000, map_natCast, hc0]
  have w307765 : PowerSeries.constantCoeff Q ≠ 0 := hQ ▸ hd
  have w985724 : j (v738330 (algebraMap ℚ K t) x y) = ι (P * Q⁻¹) := by
    rw [w673644, map_div₀, v259818 j, v454000 j, w082701, hxs, ← hwy, ← v259818 ι, ← v454000 ι,
      map_mul, div_eq_mul_inv]
    congr 1
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, PowerSeries.mul_inv_cancel _ w307765, map_one]
  have hPQ : PowerSeries.constantCoeff (P * Q⁻¹) = v952775 (t : ℚ) a b / den (t : ℚ) a := by
    rw [map_mul, PowerSeries.constantCoeff_inv, hP, hQ, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · rw [w985724]
    apply v956486
    rw [hPQ]
    exact div_ne_zero hn hd
  · rw [w985724, v925346, hPQ]

theorem v400669 {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (hρ : Function.Surjective ρ) (z : V) (hz : ρ z ≠ 0) : (z : K)⁻¹ ∈ V := by
  have w441061 : RingHom.ker ρ = IsLocalRing.maximalIdeal V :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
  have hu : IsUnit z := by
    by_contra hu
    apply hz
    rw [← RingHom.mem_ker, w441061, IsLocalRing.mem_maximalIdeal]
    exact hu
  obtain ⟨v, w573381⟩ := hu.exists_right_inv
  have hv' : (z : K) * (v : K) = 1 := by
    have := congrArg Subtype.val w573381
    simpa using this
  rw [← eq_inv_of_mul_eq_one_right hv']
  exact v.2

theorem w937232 {K K' : Type} [Field K] [Field K'] [Algebra ℚ K] [Algebra K K']
    [Algebra ℚ K'] [IsScalarTower ℚ K K'] (x : K) (d n : ℕ) (hx : finrank ℚ⟮x⟯ K = d)
    (hd : 0 < d) (hK : finrank K K' = n) (hn : 0 < n) :
    finrank ℚ⟮algebraMap K K' x⟯ K' = d * n := by
  set E := ℚ⟮x⟯
  haveI : FiniteDimensional E K := Module.finite_of_finrank_pos (by omega)
  haveI : FiniteDimensional K K' := Module.finite_of_finrank_pos (by omega)
  have h1 : finrank E K' = d * n := by rw [← Module.finrank_mul_finrank E K K', hx, hK]
  set ι := IsScalarTower.toAlgHom ℚ K K'
  have w428092 : E.map ι = ℚ⟮algebraMap K K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let f : E →+* ↥(E.map ι) := (ι.toRingHom.comp (algebraMap E K)).codRestrict
    (E.map ι).toSubring (fun z => ⟨z, z.2, rfl⟩)
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun ⟨z, hz⟩ => ?_⟩
    · apply Subtype.ext
      have := congrArg Subtype.val h
      exact ι.toRingHom.injective this
    · obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨⟨y, hy⟩, rfl⟩
  have h2 : finrank (E.map ι) K' = d * n := by
    rw [← h1]
    symm
    refine Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective f hf) (RingEquiv.refl K') ?_
    ext z
    rfl
  rw [w428092] at h2
  exact h2

theorem v579139 (b : w625153) (w031574 : w466856) (hyp : w994326) (red : w963565)
    (w211884 : w190338) (n t : ℕ) (hn : 0 < n) {K0 K' : Type} [Field K0] [Field K']
    [Algebra ℚ K0] [Algebra K0 K'] [Algebra ℚ K'] [IsScalarTower ℚ K0 K'] {x y : K0}
    (hH : w160444 (v220501 (t : ℚ)) x y) {w : K'}
    (hw : v691215 n (v738330 (algebraMap ℚ K0 t) x y) w) (v : FinitePlace ℚ)
    (w573381 : v (6 * n * (t * (t + 1) * (3 * t - 1) * (t - 3))) = 1) :
    w130293 K' (2 * n + 1 - n.gcd 4) v.1 := by
  set N : ℤ := 6 * n * ((t : ℤ) * (t + 1) * (3 * t - 1) * (t - 3)) with hN
  have w974297 : v (N : ℚ) = 1 := by
    rw [hN]
    push_cast
    exact w573381
  have hfac : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (6 : κ) ≠ 0 ∧ (n : κ) ≠ 0 ∧
      (t : κ) * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 := by
    intro κ _ h
    rw [hN] at h
    push_cast at h
    obtain ⟨h', hP⟩ := mul_ne_zero_iff.mp h
    obtain ⟨w911673, hn'⟩ := mul_ne_zero_iff.mp h'
    exact ⟨w911673, hn', hP⟩
  have w926297 : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → v407544 2 (v220501 (t : κ)) := by
    intro κ _ h
    obtain ⟨w911673, -, hP⟩ := hfac κ h
    exact (b.w297097 κ t w911673).1 hP
  have w523757 : w160444 ((v220501 (t : ℤ)).map (Int.castRingHom ℚ)) x y := by
    rw [w187608]
    exact hH
  obtain ⟨V, κ, L, _, _, _, ρ, hxV, hyV, hfin, w368485, w418967, w132521⟩ :=
    hyp ℚ K0 (v220501 (t : ℤ)) N x y v (fun κ _ h => by
      have hg := w926297 κ h
      rw [w187608]
      exact ⟨hg.1, hg.2.1, by rw [hg.2.2.1]; norm_num⟩) w974297 w523757
  rw [w187608] at w132521
  obtain ⟨w367055, w272951, w532583⟩ := hfac κ w368485
  haveI := hfin
  set xV : V := ⟨x, hxV⟩
  set w328124 : V := ⟨y, hyV⟩
  have w992962 : ρ xV ≠ 0 := fun h0 => w418967.2.2.2.1 (RingHom.mem_range.mpr ⟨0, by rw [map_zero, h0]⟩)
  have w610867 : (t : L) - 3 ≠ 0 := by
    have e : (t : L) - 3 = algebraMap κ L ((t : κ) - 3) := by
      simp only [map_sub, map_natCast, map_ofNat]
    rw [e]
    exact (_root_.map_ne_zero _).mpr (right_ne_zero_of_mul w532583)
  set w285140 : V := den (t : V) xV
  have w457600 : ρ w285140 = den (t : L) (ρ xV) := by
    rw [v454000]
    simp only [map_natCast]
  have w747482 : ρ w285140 ≠ 0 := by
    rw [w457600]
    exact mul_ne_zero (pow_ne_zero _ w610867) (pow_ne_zero _ w992962)
  have hinv := v400669 ρ w418967.2.1 w285140 w747482
  set w249025 : V := v952775 (t : V) xV w328124 * ⟨(w285140 : K0)⁻¹, hinv⟩
  have w617474 : ((v952775 (t : V) xV w328124 : V) : K0) = v952775 (t : K0) x y := by
    have e := v259818 V.subtype (t : V) xV w328124
    simp only [map_natCast] at e
    exact e
  have w635651 : (w285140 : K0) = den (t : K0) x := by
    have e := v454000 V.subtype (t : V) xV
    simp only [map_natCast] at e
    exact e
  have w579870 : (w285140 : K0) ≠ 0 := fun h0 => w747482 (by rw [show w285140 = 0 from Subtype.ext h0, map_zero])
  have w118556 : (w249025 : K0) = v738330 (algebraMap ℚ K0 t) x y := by
    show ((v952775 (t : V) xV w328124 : V) : K0) * (w285140 : K0)⁻¹ = _
    rw [w617474, w673644, map_natCast, ← w635651, div_eq_mul_inv]
  have w127671 : ρ w249025 = v738330 (algebraMap κ L t) (ρ xV) (ρ w328124) := by
    have hmul : w249025 * w285140 = v952775 (t : V) xV w328124 := Subtype.ext (by
      show ((v952775 (t : V) xV w328124 : V) : K0) * (w285140 : K0)⁻¹ * w285140 = _
      rw [inv_mul_cancel_right₀ w579870])
    have e : ρ w249025 = ρ (v952775 (t : V) xV w328124) / ρ w285140 := by
      rw [eq_div_iff w747482, ← map_mul, hmul]
    rw [e, v259818, w457600, w673644]
    simp only [map_natCast]
  have w458281 : 6 * ((t : κ) * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 := mul_ne_zero w367055 w532583
  have w488069 := w211884 κ L L n (t : κ) (ρ xV) (ρ w328124) inferInstance w272951 w458281 w132521
  obtain ⟨L', _, _, w', hw'⟩ := w031574 L n (ρ w249025) hn (by rw [w127671]; exact w488069.1)
  letI : Algebra κ L' := ((algebraMap L L').comp (algebraMap κ L)).toAlgebra
  haveI : IsScalarTower κ L L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have w698589 := (w211884 κ L L' n (t : κ) (ρ xV) (ρ w328124) inferInstance w272951 w458281 w132521).2 w'
    (by rw [← w127671]; exact hw')
  exact red ℚ K0 K' κ L L' v.1 V ρ xV w249025 _ n w w' hn w418967 (by rw [w118556]; exact hw) hw' w698589

end w822408

theorem w775479 : w166276 := by
  intro b w031574 w488423 hyp red w211884 n t a hn ht ha
  have ht' : (13 : ℚ) ≤ t := by exact_mod_cast ht
  set w128421 : ℚ := (3 * (t : ℚ) ^ 2 - 10 * t - 1) * (3 * (t : ℚ) ^ 2 + 2 * t + 3) *
    ((t : ℚ) ^ 2 + 10 * t - 3) / (32 * ((t : ℚ) - 1) ^ 3 * ((t : ℚ) + 1) ^ 2) with w917417
  have h1 : (t : ℚ) - 1 ≠ 0 := by intro h; linarith
  have h2 : (t : ℚ) + 1 ≠ 0 := by intro h; linarith
  have h3 : (t : ℚ) - 3 ≠ 0 := by intro h; linarith
  have h4 : (t : ℚ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  have h5 : 3 * (t : ℚ) ^ 2 + 6 * t - 1 ≠ 0 := by intro h; nlinarith
  have w911673 : 3 * (t : ℚ) ^ 2 - 10 * t - 1 ≠ 0 := by intro h; nlinarith
  have h7 : 3 * (t : ℚ) ^ 2 + 2 * t + 3 ≠ 0 := by intro h; nlinarith
  have w376869 : (t : ℚ) ^ 2 + 10 * t - 3 ≠ 0 := by intro h; nlinarith
  have w004267 : (t : ℚ) ≠ 0 := by intro h; linarith
  have w754179 : 3 * (t : ℚ) - 1 ≠ 0 := by intro h; linarith
  have w156631 : w128421 ≠ 0 := by
    rw [w917417]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero w911673 h7) w376869)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h1)) (pow_ne_zero _ h2))
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact div_ne_zero h5 (mul_ne_zero four_ne_zero h4)
  have hden : w822408.den (t : ℚ) a ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ ha0)
  have hcov : w822408.v952775 (t : ℚ) a w128421 = w822408.den (t : ℚ) a := by
    rw [ha, w917417]
    unfold w822408.v952775 w822408.den
    field_simp
    ring
  have hb2 : w128421 ^ 2 = (v220501 (t : ℚ)).eval a := by
    rw [ha, w917417]
    simp only [v220501, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat, eval_one]
    field_simp
    ring
  have w827053 : (t : ℚ) * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero w004267 h2) w754179) h3
  obtain ⟨K0, _, _, x, y, hH⟩ := b.w520818 ℚ (v220501 (t : ℚ))
  have w620491 : v407544 2 (v220501 (t : ℚ)) := (b.w297097 ℚ (t : ℚ) (by norm_num)).1 w827053
  have w795580 : 0 < (v220501 (t : ℚ)).natDegree := by rw [w620491.2.2.1]; norm_num
  have hnorm : finrank ℚ⟮x⟯ K0 = 2 :=
    (b.normal ℚ K0 (v220501 (t : ℚ)) x y w620491.1 w620491.2.1 w795580 hH).1
  obtain ⟨w271445, hj0⟩ :=
    b.w187014 ℚ K0 (v220501 (t : ℚ)) x y w620491.1 w620491.2.1 w795580 hH a w128421 w156631 hb2
  have w293824 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have w302121 : 6 * ((t : ℚ) * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 :=
    mul_ne_zero (by norm_num) w827053
  have w234986 := w211884 ℚ K0 K0 n (t : ℚ) x y inferInstance w293824 w302121 hH
  obtain ⟨K', _, _, w, hw⟩ := w031574 K0 n _ hn w234986.1
  letI : Algebra ℚ K' := ((algebraMap K0 K').comp (algebraMap ℚ K0)).toAlgebra
  haveI : IsScalarTower ℚ K0 K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcg := w211884 ℚ K0 K' n (t : ℚ) x y inferInstance w293824 w302121 hH
  obtain ⟨w472461, w734129⟩ := w822408.w930249 t x y a w128421 w271445 hj0 hden (hcov ▸ hden)
  obtain ⟨j', hj', -, -⟩ := w488423 ℚ K0 K' n _ w w271445 1 w293824 hw one_ne_zero w472461
    (by rw [w734129, hcov, div_self hden, one_pow])
  refine ⟨K', inferInstance, inferInstance, algebraMap K0 K' x, algebraMap K0 K' y, j', w128421,
    ?_, ?_, ?_, hcg.2 w hw, ?_⟩
  · have hy := hH.2.1
    rw [← w822408.w187608 ℚ t, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap] at hy
    rw [← map_pow, hy, Polynomial.aeval_algebraMap_apply]
  · refine ⟨?_, ?_, ?_, w156631⟩ <;> rw [hj']
    exacts [hj0.1, hj0.2.1, hj0.2.2.1]
  · exact w822408.w937232 x 2 n hnorm two_pos hw.2.2 hn
  · intro v w573381
    exact w822408.v579139 b w031574 hyp red w211884 n t hn hH hw v w573381

end w439130.w705092.w113691
