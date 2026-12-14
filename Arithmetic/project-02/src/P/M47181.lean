import P.M83051

namespace w439130.w902588

open scoped Classical

section Helpers

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem w697992 (P : w877358 k F) : P.v121985 0 = 0 := by
  have w181343 : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  have hnot : ¬ BddAbove (Set.univ : Set ℕ) := not_bddAbove_univ
  unfold w877358.v121985 w877358.w600707
  rw [w181343, Nat.sSup_of_not_bddAbove hnot]
  simp

private theorem w082752 (P : w877358 k F) (z f : F) (i : ℤ) :
    (P.v891008 z f).coeff i = P.v010477 z i f := by
  have h : (Function.support fun i => P.v010477 z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.v121985 f, ?_⟩).isPWO
    intro i hi
    by_contra hlt
    exact hi (by simp [w877358.v010477, lt_of_not_ge hlt])
  simp [w877358.v891008, h]

private theorem w366059 [w030724 k F] (hmul : w458836) (hconst : w620385) (P : w877358 k F)
    (z : F) (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.v891008 z f) {f : F} (hf : f ≠ 0) :
    (φ f).order = P.v121985 f := by
  have low : ∀ g : F, g ≠ 0 → P.v121985 g ≤ (φ g).order := by
    intro g hg
    have w713276 : φ g ≠ 0 := (map_ne_zero φ).mpr hg
    by_contra hlt
    push Not at hlt
    have hc : (φ g).coeff (φ g).order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.mp w713276
    have w639332 : ∀ i, (φ g).coeff i = P.v010477 z i g := fun i => by rw [hφ g, w082752]
    rw [w639332] at hc
    exact hc (by simp [w877358.v010477, hlt])
  have hsum : P.v121985 f + P.v121985 f⁻¹ = 0 := by
    rw [← hmul k F P f f⁻¹ hf (inv_ne_zero hf), mul_inv_cancel₀ hf, ← map_one (algebraMap k F)]
    exact hconst k F P 1 one_ne_zero
  have horder : (φ f).order + (φ f⁻¹).order = 0 := by
    rw [← HahnSeries.order_mul ((map_ne_zero φ).mpr hf) ((map_ne_zero φ).mpr (inv_ne_zero hf)),
      ← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one]
  have h1 := low f hf
  have h2 := low f⁻¹ (inv_ne_zero hf)
  omega

private def w293677 {E : Type} [Field E] [Algebra k E] (A : Derivation ℤ E E)
    (h : ∀ c : k, A (algebraMap k E c) = 0) : Derivation k E E where
  toFun := A
  map_add' := A.map_add
  map_smul' c e := by
    simp only [RingHom.id_apply, Algebra.smul_def, A.leibniz, h, Algebra.algebraMap_self,
      mul_zero, add_zero]
  map_one_eq_zero' := A.map_one_eq_zero
  leibniz' := A.leibniz

end Helpers

section Local

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [w030724 k F] [w030724 k E]

private theorem w755835 (hmul : w458836) (hconst : w620385) (hmem : w420554)
    (w320757 : w478370) (w092302 : w898008) (w241760 : w742985) (w354342 : w503973)
    (w197245 : w491458) (w798356 : Frame k F) (w719105 : Frame k E)
    (hD : ∀ f : F, w719105.D (algebraMap F E f) = algebraMap F E (w798356.D f)) (Q : w877358 k E) :
    w719105.K Q = (Q.w444202 F : ℤ) * w798356.K (Q.v746011 F) + Q.w444202 F - 1 := by
  have : CharZero k := w030724.w734117 (F := F)
  obtain ⟨t, ht⟩ := w320757 k F (Q.v746011 F)
  obtain ⟨w, hw⟩ := w320757 k E Q
  have w846707 : t ≠ 0 := by
    rintro rfl
    rw [w697992] at ht
    exact zero_ne_one ht
  have hte : Q.v121985 (algebraMap F E t) = Q.w444202 F := by rw [w092302 k F E Q t w846707, ht, mul_one]
  have hpos : 0 < (Q.w444202 F : ℤ) := by
    have hsum : (Q.v746011 F).v121985 t + (Q.v746011 F).v121985 t⁻¹ = 0 := by
      rw [← hmul k F _ t t⁻¹ w846707 (inv_ne_zero w846707), mul_inv_cancel₀ w846707,
        ← map_one (algebraMap k F)]
      exact hconst k F _ 1 one_ne_zero
    have hinv : Q.v121985 (algebraMap F E t⁻¹) = -(Q.w444202 F : ℤ) := by
      rw [w092302 k F E Q t⁻¹ (inv_ne_zero w846707)]
      have h1 : (Q.v746011 F).v121985 t⁻¹ = -1 := by linarith
      rw [h1]
      ring
    have w868941 : t⁻¹ ∉ (Q.v746011 F).R := by
      rw [hmem k F _ t⁻¹]
      rintro (h | h)
      · exact inv_ne_zero w846707 h
      · linarith
    have w882707 : ¬ Q.v494659 0 (algebraMap F E t⁻¹) := by
      rw [← hmem k E Q]
      exact fun h => w868941 (ValuationSubring.mem_comap.mpr h)
    simp only [w877358.v494659, not_or, not_le] at w882707
    linarith [w882707.2]
  obtain ⟨φ, hφ, -⟩ := w354342 k E Q w hw
  have w639332 : ∀ f i, (φ f).coeff i = Q.v010477 w i f := fun f i => by rw [hφ, w082752]
  have hb : ∀ c : k, (w719105.D.restrictScalars ℤ) (algebraMap k E c) =
      algebraMap k E ((0 : Derivation ℤ k k) c) := by
    intro c
    simp
  have w365541 : ∀ (f : E) (i : ℤ), Q.v010477 w i (w719105.D f) =
      ∑ j ∈ Finset.Icc (Q.v121985 (w719105.D w)) (i + 1 - Q.v121985 f),
        Q.v010477 w j (w719105.D w) * ((i - j + 1 : ℤ) : k) * Q.v010477 w (i - j + 1) f := by
    intro f i
    have h := (w197245 k E Q w (w719105.D.restrictScalars ℤ) 0 hw hb).2 f i
    simpa only [Derivation.restrictScalars_apply, Derivation.zero_apply, zero_add] using h
  have w188873 : w719105.D w ≠ 0 := by
    intro h0
    have w264725 : ∀ i, (φ (w719105.D w719105.x)).coeff i = 0 := by
      intro i
      rw [w639332, w365541, h0]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← w639332, map_zero, HahnSeries.coeff_zero, zero_mul, zero_mul]
    have h1 : φ (w719105.D w719105.x) = 0 := HahnSeries.ext (funext w264725)
    rw [w719105.hD, map_one] at h1
    exact one_ne_zero h1
  have hlead : ∀ f : E, f ≠ 0 → Q.v010477 w (Q.v121985 f) f ≠ 0 := by
    intro f hf
    rw [← w639332, ← w366059 hmul hconst Q w φ hφ hf]
    exact mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero φ).mpr hf)
  have w499847 : algebraMap F E t ≠ 0 := (map_ne_zero _).mpr w846707
  have w800715 : ∀ i < Q.v121985 (w719105.D w) + Q.w444202 F - 1, Q.v010477 w i (w719105.D (algebraMap F E t)) = 0 := by
    intro i hi
    rw [w365541, hte, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hat : Q.v010477 w (Q.v121985 (w719105.D w) + Q.w444202 F - 1) (w719105.D (algebraMap F E t)) ≠ 0 := by
    rw [w365541, hte, show Q.v121985 (w719105.D w) + (Q.w444202 F : ℤ) - 1 + 1 - Q.w444202 F = Q.v121985 (w719105.D w) by ring,
      Finset.Icc_self, Finset.sum_singleton,
      show Q.v121985 (w719105.D w) + (Q.w444202 F : ℤ) - 1 - Q.v121985 (w719105.D w) + 1 = Q.w444202 F by ring]
    refine mul_ne_zero (mul_ne_zero (hlead _ w188873) ?_) ?_
    · have w713276 : Q.w444202 F ≠ 0 := by omega
      exact_mod_cast w713276
    · rw [← hte]
      exact hlead _ w499847
  have w404670 : w719105.D (algebraMap F E t) ≠ 0 := by
    intro h0
    rw [h0, ← w639332, map_zero, HahnSeries.coeff_zero] at hat
    exact hat rfl
  have w622704 : Q.v121985 (w719105.D (algebraMap F E t)) = Q.v121985 (w719105.D w) + Q.w444202 F - 1 := by
    rw [← w366059 hmul hconst Q w φ hφ w404670]
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rwa [w639332])) ?_
    by_contra hlt
    push Not at hlt
    exact mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero φ).mpr w404670)
      (by rw [w639332]; exact w800715 _ hlt)
  have w307709 : w798356.D t ≠ 0 := fun h => w404670 (by rw [hD, h, map_zero])
  have w327926 : Q.v121985 (w719105.D (algebraMap F E t)) = Q.w444202 F * (Q.v746011 F).v121985 (w798356.D t) := by
    rw [hD]
    exact w092302 k F E Q _ w307709
  rw [w241760 k E w719105 Q w hw, w241760 k F w798356 _ t ht]
  linear_combination w622704 - w327926

end Local

theorem w379354 : w711883 := by
  intro hsum w092302 w187450 w241760 hframe w855606 _ w616896 w837113 hmul _ hconst hmem w320757 _ k F E
    _ _ _ _ _ _ _ _ _ _
  have : CharZero k := w030724.w734117 (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨x, hx, -⟩ := w030724.w059386 (k := k) (F := F)
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, w252782⟩ := hframe k F x hxc
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  obtain ⟨A, hA, -⟩ := w855606 F E (D.restrictScalars ℤ)
  have w093010 : ∀ c : k, A (algebraMap k E c) = 0 := by
    intro c
    rw [IsScalarTower.algebraMap_apply k F E, hA]
    simp
  let w798356 : Frame k F := ⟨x, D, w252782⟩
  let w719105 : Frame k E := ⟨algebraMap F E x, w293677 A w093010, by
    change A (algebraMap F E x) = 1
    rw [hA, Derivation.restrictScalars_apply, w252782, map_one]⟩
  have hD : ∀ f : F, w719105.D (algebraMap F E f) = algebraMap F E (w798356.D f) := fun f => hA f
  have hloc : ∀ Q : w877358 k E, w719105.K Q = (Q.w444202 F : ℤ) * w798356.K (Q.v746011 F) + Q.w444202 F - 1 :=
    w755835 hmul hconst hmem w320757 w092302 w241760 w837113 w616896 w798356 w719105 hD
  choose T hT w555678 using fun P : w877358 k F => hsum k F E P
  have hU : ∀ Q : w877358 k E, Q ∉ w798356.K.support.biUnion T → w798356.K (Q.v746011 F) = 0 := by
    intro Q hQ
    by_contra h
    exact hQ (Finset.mem_biUnion.mpr ⟨_, Finsupp.mem_support_iff.mpr h, (hT _ Q).mp rfl⟩)
  refine ⟨w719105.K.support ∪ w798356.K.support.biUnion T, fun Q hQ => ?_, ?_⟩
  · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hQ
    have h := hloc Q
    rw [hQ.1, hU Q hQ.2] at h
    omega
  · have w549245 : w719105.K.v957260 = ∑ Q ∈ w719105.K.support ∪ w798356.K.support.biUnion T, w719105.K Q :=
      Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ => rfl)
    have w921596 : w798356.K.v957260 = ∑ P ∈ w798356.K.support, w798356.K P := rfl
    rw [Finset.sum_congr rfl (fun Q _ => hloc Q)] at w549245
    simp only [add_sub_assoc] at w549245
    rw [Finset.sum_add_distrib] at w549245
    have hdisj : Set.PairwiseDisjoint (w798356.K.support : Set (w877358 k F)) T := by
      intro P _ P' _ w713276
      exact Finset.disjoint_left.mpr fun Q h1 h2 =>
        w713276 (((hT P Q).mpr h1).symm.trans ((hT P' Q).mpr h2))
    have w137697 : ∑ Q ∈ w719105.K.support ∪ w798356.K.support.biUnion T,
        (Q.w444202 F : ℤ) * w798356.K (Q.v746011 F) = Module.finrank F E * w798356.K.v957260 := by
      rw [← Finset.sum_subset Finset.subset_union_right
        (fun Q _ hQ => by rw [hU Q hQ, mul_zero]), Finset.sum_biUnion hdisj, w921596, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.sum_congr rfl (fun Q hQ => by rw [(hT P Q).mpr hQ] :
          ∀ Q ∈ T P, (Q.w444202 F : ℤ) * w798356.K (Q.v746011 F) = (Q.w444202 F : ℤ) * w798356.K P),
        ← Finset.sum_mul, ← Nat.cast_sum, w555678 P]
    linear_combination -w187450 k E w719105 + w549245 + w137697 + (Module.finrank F E : ℤ) * w187450 k F w798356

end w439130.w902588
