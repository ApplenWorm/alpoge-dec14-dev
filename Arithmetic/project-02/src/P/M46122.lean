import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w443507

theorem w495922 {k : Type} [Field k] (s : PowerSeries k)
    (hs : PowerSeries.constantCoeff s ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ k s).order = 0 ∧
      (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
  have hc : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
    have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) s 0
    simpa using this
  have hc' : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 ≠ 0 := by rw [hc]; exact hs
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc') ?_, hc⟩
  have w713276 : HahnSeries.ofPowerSeries ℤ k s ≠ 0 := fun h => hc' (by rw [h]; rfl)
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi, hci⟩ := (HahnSeries.order_lt_iff_exists w713276).1 hlt
  apply hci
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  simp at hn
  omega

def v259120 (k : Type) [Field k] : k[X] →ₐ[k] k⸨X⸩ :=
  Polynomial.aeval (HahnSeries.single 1 1)

theorem v843430 {k : Type} [Field k] (p : k[X]) :
    v259120 k p = HahnSeries.ofPowerSeries ℤ k (p : PowerSeries k) := by
  have e : (v259120 k : k[X] →+* k⸨X⸩) =
      (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [v259120, LaurentSeries.algebraMap_apply]
    · simp [v259120]
  exact DFunLike.congr_fun e p

def shift {k : Type} [Field k] (a : k) : k[X] →ₐ[k] k⸨X⸩ :=
  (v259120 k).comp (Polynomial.aeval (X + C a))

theorem w132420 {k : Type} [Field k] (a : k) :
    shift a X = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1 := by
  simp [shift, v843430, Polynomial.coe_X, Polynomial.coe_C,
    LaurentSeries.algebraMap_apply, add_comm]

theorem w161107 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (x : K)
    (a : k) (hj : j x = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1) (p : k[X])
    (hp : p.eval a ≠ 0) : (j (aeval x p)).order = 0 ∧ (j (aeval x p)).coeff 0 = p.eval a := by
  have e : j (aeval x p) =
      HahnSeries.ofPowerSeries ℤ k ((aeval (X + C a) p : k[X]) : PowerSeries k) := by
    rw [← Polynomial.aeval_algHom_apply, hj, ← w132420, Polynomial.aeval_algHom_apply,
      Polynomial.aeval_X_left_apply, shift, AlgHom.comp_apply, v843430]
  have h0 : PowerSeries.constantCoeff ((aeval (X + C a) p : k[X]) : PowerSeries k) =
      p.eval a := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, ← comp_eq_aeval, eval_comp]
    simp
  rw [e, ← h0]
  exact w495922 _ (by rw [h0]; exact hp)

theorem w524471 {k E K' : Type} [Field k] [Field E] [Field K'] [Algebra k E] [Algebra E K']
    [Algebra k K'] [IsScalarTower k E K'] (x : E) :
    finrank k⟮algebraMap E K' x⟯ K' = finrank k⟮x⟯ E * finrank E K' := by
  let φ := IsScalarTower.toAlgHom k E K'
  have w428092 : k⟮x⟯.map φ = k⟮algebraMap E K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [Module.finrank_mul_finrank]
  let i : k⟮x⟯ ≃+* k⟮algebraMap E K' x⟯ :=
    ((k⟮x⟯.equivMap φ).trans (IntermediateField.equivOfEq w428092)).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl K') (by ext; rfl)).symm

theorem w124476 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (z : A) (p : ℤ[X]) :
    φ (aeval z p) = aeval (φ z) p :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom z p).symm

theorem w537323 {k : Type} [Field k] :
    ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)).natDegree = 3 := by
  have : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)) = X ^ 3 - C 2 := by
    simp [map_ofNat C 2]
  rw [this, natDegree_X_pow_sub_C]

theorem w964984 {k : Type} [Field k] (n : ℕ) (hn : 0 < n) :
    ((v248312 n).map (Int.castRingHom k)).natDegree = n := by
  have : ((v248312 n).map (Int.castRingHom k)) = (X - C 3) ^ n + 1 := by
    simp [v248312, map_ofNat C 3]
  rw [this]
  have hm : ((X - C (3 : k)) ^ n).natDegree = n := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hm, natDegree_one]; exact hn), hm]

theorem w952189 {k E : Type} [Field k] [PerfectField k] [Field E] [Algebra k E]
    (w572634 : w500197) (w909723 : v645707) (w015798 : w229954) (w894932 : w466856)
    (w459305 : w604024) (w892972 : w305969) (n : ℕ) (hn : 0 < n) (N : ℤ)
    (hN : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 →
      (10 : κ) ≠ 0 ∧ (((X ^ 3 - 2) * v248312 n).map (Int.castRingHom κ)).Separable)
    (hk : (N : k) ≠ 0) (x y : E)
    (hxy : w160444 ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)) x y)
    (a b c : k) (hb : b ≠ 0) (hc : c ≠ 0) (hab : b ^ 2 = a ^ 3 - 2)
    (hac : c ^ 2 = aeval a (v248312 n)) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra E K') (_ : Algebra k K')
      (_ : IsScalarTower k E K') (w : K') (j : K' →ₐ[k] k⸨X⸩),
      w113691.v691215 2 (aeval x (v248312 n)) w ∧
      (algebraMap E K' y) ^ 2 = (algebraMap E K' x) ^ 3 - 2 ∧
      w ^ 2 = aeval (algebraMap E K' x) (v248312 n) ∧
      w115927 j (algebraMap E K' x) (algebraMap E K' y) a b ∧ w115927 j (algebraMap E K' x) w a c ∧
      finrank k⟮algebraMap E K' x⟯ K' = 4 ∧ w782387 k K' (n + 1) := by
  obtain ⟨w754179, hsep⟩ := hN k hk
  have h2 : (2 : k) ≠ 0 := fun h => w754179 (by rw [show (10 : k) = 5 * 2 by norm_num, h, mul_zero])
  set G := (X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k) with hG
  set H := (v248312 n).map (Int.castRingHom k) with hH
  have hGH : (G * H).Separable := by rw [hG, hH, ← Polynomial.map_mul]; exact hsep
  have w944467 : G.natDegree = 3 := w537323
  have w403624 : 0 < H.natDegree := by rw [hH, w964984 n hn]; exact hn
  have w708344 : ∀ (A : Type) [CommRing A] [Algebra k A] (z : A),
      aeval z H = aeval z (v248312 n) := by
    intro A _ _ z; rw [hH, ← algebraMap_int_eq, aeval_map_algebraMap]
  have w860779 : aeval x G = x ^ 3 - 2 := by
    rw [hG, ← algebraMap_int_eq, aeval_map_algebraMap]; simp [map_ofNat]
  have w887421 : w703637 2 (aeval x (v248312 n)) := by
    rw [← w708344]; exact (w892972 k E E G H x y inferInstance h2 hGH w944467 w403624 hxy).1
  obtain ⟨K', _, _, w, hw⟩ := w894932 E 2 (aeval x (v248312 n)) two_pos w887421
  letI : Algebra k K' := ((algebraMap E K').comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w914767 : 0 < G.natDegree := by rw [w944467]; norm_num
  obtain ⟨j, hj⟩ := w572634 k E G x y h2 hGH.of_mul_left w914767 hxy a b hb (by rw [hab, hG]; simp)
  have w627908 : H.eval a = c ^ 2 := by rw [← coe_aeval_eq_eval, w708344, hac]
  obtain ⟨w472461, w639332⟩ := w161107 j x a hj.1 H (by rw [w627908]; exact pow_ne_zero 2 hc)
  rw [w708344] at w472461 w639332
  obtain ⟨j', w085855, w756781, w972653⟩ := w459305 k E K' 2 (aeval x (v248312 n)) w j c
    (by exact_mod_cast h2) hw hc w472461 (by rw [w639332, w627908])
  have hfin : finrank k⟮algebraMap E K' x⟯ K' = 4 := by
    rw [w524471, (w909723 k E G x y h2 hGH.of_mul_left w914767 hxy).1, hw.2.2]
  have hfd : FiniteDimensional k⟮algebraMap E K' x⟯ K' :=
    Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
  have hunif : ∃ t, (j' t).order = 1 := by
    refine ⟨algebraMap E K' x - algebraMap k K' a, ?_⟩
    rw [map_sub, w085855, hj.1, AlgHom.commutes, add_sub_cancel_left,
      HahnSeries.order_single one_ne_zero]
  obtain ⟨g, hg⟩ := w015798 k K' (algebraMap E K' x) j' hfd hunif
  have hwH : w113691.v691215 2 (aeval x H) w := by rw [w708344]; exact hw
  have hgn := (w892972 k E K' G H x y inferInstance h2 hGH w944467 w403624 hxy).2 w g hwH hg
  rw [hH, w964984 n hn] at hgn
  have hy2 : (algebraMap E K' y) ^ 2 = (algebraMap E K' x) ^ 3 - 2 := by
    rw [← map_pow, hxy.2.1, w860779, map_sub, map_pow, map_ofNat]
  have w503105 : w ^ 2 = aeval (algebraMap E K' x) (v248312 n) := by
    rw [hw.1, w124476]
  have w193595 : w115927 j' (algebraMap E K' x) (algebraMap E K' y) a b :=
    ⟨by rw [w085855]; exact hj.1, by rw [w085855]; exact hj.2.1, by rw [w085855]; exact hj.2.2.1, hb⟩
  have w527852 : w115927 j' (algebraMap E K' x) w a c := ⟨by rw [w085855]; exact hj.1, w756781, w972653, hc⟩
  exact ⟨K', inferInstance, inferInstance, inferInstance, inferInstance, w, j', hw, hy2, w503105,
    w193595, w527852, hfin, hgn ▸ hg⟩

end w443507

theorem w443507 : w282838 := by
  intro hB w015798 w894932 w459305 w169402 w028394 w185815 w892972 n hn
  obtain ⟨N, w595136, hN⟩ := w185815 n hn
  refine ⟨N, w595136, ?_⟩
  intro F _ _ a b c hb hc hab hac
  obtain ⟨E, _, _, x, y, hxy⟩ := hB.w520818 F ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom F))
  have hNF : (N : F) ≠ 0 := by exact_mod_cast w595136
  obtain ⟨K', _, _, _, _, w, j, hw, hy2, w503105, w193595, w527852, hfin, hgen⟩ :=
    w443507.w952189 hB.w187014 hB.normal w015798 w894932 w459305 w892972 n hn N hN hNF
      x y hxy a b c hb hc hab hac
  refine ⟨K', inferInstance, inferInstance, algebraMap E K' x, algebraMap E K' y, w, j, hy2, w503105,
    w193595, w527852, hfin, hgen, ?_⟩
  intro v w573381
  have w500537 : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (2 : κ) ≠ 0 ∧
      ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom κ)).Separable ∧
      0 < ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom κ)).natDegree := by
    intro κ _ hκ
    obtain ⟨w754179, hsep⟩ := hN κ hκ
    refine ⟨fun h => w754179 (by rw [show (10 : κ) = 5 * 2 by norm_num, h, mul_zero]), ?_, ?_⟩
    · rw [Polynomial.map_mul] at hsep; exact hsep.of_mul_left
    · rw [w443507.w537323]; norm_num
  obtain ⟨V, κ, L, _, _, _, ρ, hx, hy, w792946, w368485, w418967, w635002⟩ :=
    w169402 F E (X ^ 3 - 2) N x y v w500537 w573381 hxy
  obtain ⟨w754179, -⟩ := hN κ w368485
  have h5 : (5 : κ) ≠ 0 := fun h => w754179 (by rw [show (10 : κ) = 2 * 5 by norm_num, h, mul_zero])
  have h31 : (1 : κ) ^ 2 = aeval (3 : κ) (v248312 n) := by
    rw [v248312, map_add, map_pow, map_sub, aeval_X, map_ofNat, map_one, sub_self,
      zero_pow hn.ne', zero_add, one_pow]
  obtain ⟨L', _, _, _, _, w', w271445, hw', -, -, -, -, -, w767222⟩ :=
    w443507.w952189 hB.w187014 hB.normal w015798 w894932 w459305 w892972 n hn N hN w368485
      (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩) w635002 3 5 1 h5 one_ne_zero (by norm_num) h31
  let f : V := aeval (⟨x, hx⟩ : V) (v248312 n)
  have hf : (f : E) = aeval x (v248312 n) := w443507.w124476 V.subtype _ _
  have w127671 : ρ f = aeval (ρ ⟨x, hx⟩) (v248312 n) := w443507.w124476 ρ _ _
  exact w028394 F E K' κ L L' v.1 V ρ ⟨x, hx⟩ f (n + 1) 2 w w' two_pos w418967 (hf ▸ hw)
    (w127671 ▸ hw') w767222

end w439130.w705092.w113691
