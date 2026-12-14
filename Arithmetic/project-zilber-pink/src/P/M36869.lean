import Mathlib
import P.M85954
import P.M96382
import P.M59705
import P.M21818

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.F.w959534

open w733392 w733392.F Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K}

local notation "w702044" => AlgebraicClosure K
local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem w838826 : @Algebra.IsAlgebraic ℚ w702044 _ _ DivisionRing.toRatAlgebra := by
  have h := Algebra.IsAlgebraic.trans ℚ K w702044
  convert h

theorem w225770 : @IsAlgClosure ℚ w702044 _ _ DivisionRing.toRatAlgebra _ := ⟨inferInstance, w838826⟩

theorem w977797 (X : IntermediateField ℚ w702044) :
    Normal ℚ (IntermediateField.normalClosure ℚ X w702044) := by
  have := w225770 (K := K)
  have hN : @Normal ℚ w702044 _ _ DivisionRing.toRatAlgebra := IsAlgClosure.normal _ _
  exact normalClosure.normal ℚ X w702044

theorem w912805 (X : IntermediateField ℚ w702044) :
    IsGalois ℚ (IntermediateField.normalClosure ℚ X w702044) := by
  have := w225770 (K := K)
  have hS : @Algebra.IsSeparable ℚ w702044 _ _ DivisionRing.toRatAlgebra := IsAlgClosure.separable _ _
  have := Algebra.isSeparable_tower_bot_of_isSeparable ℚ (IntermediateField.normalClosure ℚ X w702044) w702044
  have := w977797 X
  exact IsGalois.mk

theorem w368334 (S S' : Set w702044) (hS : S.Finite) (hS' : S'.Finite) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K w702044) ∪ S ∪ S')) := by
  have := w838826 (K := K)
  have : Finite S := hS
  have : Finite S' := hS'
  rw [IntermediateField.adjoin_union, IntermediateField.adjoin_union]
  have h1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have w860464 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S') :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have h2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K w702044))) := by
    have e : IntermediateField.adjoin ℚ (Set.range (algebraMap K w702044)) =
        (algebraMap K w702044).toRatAlgHom.fieldRange := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨a, rfl⟩
        exact ⟨a, rfl⟩
      · rintro _ ⟨a, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    rw [e]
    exact LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField _).toLinearEquiv
  infer_instance

theorem w809505 (fr : Frame W) (T : w300491 W) {x : w702044}
    (hx : x ∈ Set.range (algebraMap K w702044) ∪ Set.range fr.e ∪ {fr.s, fr.w081232.s, fr.w273695.s,
      w972207 (fr.v749107 T), w281531 (fr.v749107 T), w972207 (fr.w081232.v749107 T), w281531 (fr.w081232.v749107 T), w972207 (fr.w273695.v749107 T),
      w281531 (fr.w273695.v749107 T)}) : x ∈ w925012 fr T :=
  IntermediateField.le_normalClosure _ (IntermediateField.subset_adjoin _ _ hx)

theorem w175668 (fr : Frame W) (T : w300491 W) : FiniteDimensional ℚ (w925012 fr T) := by
  have := w368334 (Set.range fr.e) ({fr.s, fr.w081232.s, fr.w273695.s, w972207 (fr.v749107 T), w281531 (fr.v749107 T),
    w972207 (fr.w081232.v749107 T), w281531 (fr.w081232.v749107 T), w972207 (fr.w273695.v749107 T), w281531 (fr.w273695.v749107 T)} : Set w702044)
    (Set.finite_range _) (Set.toFinite _)
  unfold w925012
  infer_instance

theorem w461843 (fr : Frame W) (T : w300491 W) : NumberField (w925012 fr T) :=
  { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (w925012 fr T)).injective
    to_finiteDimensional := w175668 fr T }

theorem w395678 (fr : Frame W) (T : w300491 W) : IsGalois ℚ (w925012 fr T) := by
  unfold w925012
  exact w912805 _

theorem w414807 (fr : Frame W) (y : w702044)
    (hy : y ∈ W.twoTorsionPolynomial.toPoly.rootSet w702044) : ∃ i, y = fr.e i := by
  have h := ((mem_rootSet).1 hy).2
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at h
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have w604278 : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have w535042 : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  obtain ⟨v2, w490815, v6⟩ := w733392.C.w409227.w670423 fr
  rw [hb2, w604278, w535042, v2, w490815, v6] at h
  have h3 : 4 * ((y - fr.e 0) * ((y - fr.e 1) * (y - fr.e 2))) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · norm_num at h4
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact ⟨0, sub_eq_zero.1 h5⟩
  rcases mul_eq_zero.1 h5 with w911673 | w911673
  · exact ⟨1, sub_eq_zero.1 w911673⟩
  · exact ⟨2, sub_eq_zero.1 w911673⟩

theorem w028132 (fr : Frame W) (T : w300491 W) (x : w702044) (hx : x ∈ w646443 W) : x ∈ w925012 fr T := by
  let X := IntermediateField.adjoin ℚ (Set.range (algebraMap K w702044) ∪ Set.range fr.e ∪
    {fr.s, fr.w081232.s, fr.w273695.s, w972207 (fr.v749107 T), w281531 (fr.v749107 T), w972207 (fr.w081232.v749107 T), w281531 (fr.w081232.v749107 T),
      w972207 (fr.w273695.v749107 T), w281531 (fr.w273695.v749107 T)})
  let X' : IntermediateField K w702044 := X.toSubfield.toIntermediateField
    (fun r => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨r, rfl⟩)))
  have h1 : ∀ y, y ∈ X → y ∈ X' := fun y h => h
  have h2 : ∀ y, y ∈ X' → y ∈ X := fun y h => h
  have hle : w646443 W ≤ X' := by
    unfold w646443
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨i, rfl⟩ := w414807 fr y hy
    exact h1 _ (IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inr ⟨i, rfl⟩)))
  exact IntermediateField.le_normalClosure X (h2 _ (hle hx))

theorem w858157 [W.IsElliptic] (E : IntermediateField ℚ w702044) (fr' : Frame W) (T : w300491 W)
    (hl : fr'.lam ∈ E) (hx : w972207 (fr'.v749107 T) ∈ E) (hy : w281531 (fr'.v749107 T) ∈ E) :
    ∃ w177507 : (w651222 (⟨fr'.lam, hl⟩ : E)).toAffine.Point, addOrderOf w177507 = addOrderOf T ∧
      ((w972207 w177507 : E) : w702044) = w972207 (fr'.v749107 T) ∧ ((w281531 w177507 : E) : w702044) = w281531 (fr'.v749107 T) := by
  classical
  obtain ⟨_, w081924, hbij⟩ := w733392.C.w998465 K W fr'
  have w472461 : addOrderOf (fr'.v749107 T) = addOrderOf T :=
    addOrderOf_injective (AddMonoidHom.mk' fr'.v749107 w081924) hbij.1 T
  obtain ⟨m, hm, hms⟩ := w733392.C.w082847 E w702044 (algebraMap E w702044) ⟨fr'.lam, hl⟩
  rw [← w472461]
  generalize fr'.v749107 T = P at hx hy ⊢
  cases P with
  | zero =>
    refine ⟨0, ?_, rfl, rfl⟩
    show addOrderOf (0 : (w651222 (⟨fr'.lam, hl⟩ : E)).toAffine.Point) = addOrderOf (0 : (w651222 fr'.lam).toAffine.Point)
    simp
  | some x y h =>
    have hW : (w651222 (⟨fr'.lam, hl⟩ : E)).toAffine.map (algebraMap E w702044) = (w651222 fr'.lam).toAffine := by
      ext <;> simp [w651222, v150566]
    have h' : (w651222 (⟨fr'.lam, hl⟩ : E)).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ := by
      refine ((w651222 (⟨fr'.lam, hl⟩ : E)).toAffine.map_nonsingular (algebraMap E w702044).injective
        ⟨x, hx⟩ ⟨y, hy⟩).1 ?_
      rw [hW]
      exact h
    refine ⟨.some ⟨x, hx⟩ ⟨y, hy⟩ h', ?_, rfl, rfl⟩
    obtain ⟨_, he⟩ := hms ⟨x, hx⟩ ⟨y, hy⟩ h'
    rw [← addOrderOf_injective m hm, he]
    rfl

end

end w733392.F.w959534

namespace w733392.F

open w733392.F.w959534

theorem w316806 : w750224 := by
  intro K _ _ W _ N T hS fr
  refine ⟨w461843 fr T, w395678 fr T, fun x hx => w028132 fr T x hx, ?_⟩
  intro fr' w511102
  have he : ∀ j, fr.e j ∈ w925012 fr T := fun j => w809505 fr T (Or.inl (Or.inr ⟨j, rfl⟩))
  have key : ∀ fr' : Frame W, (∀ j, fr'.e j ∈ w925012 fr T) → w972207 (fr'.v749107 T) ∈ w925012 fr T →
      w281531 (fr'.v749107 T) ∈ w925012 fr T →
      ∃ (hl : fr'.lam ∈ w925012 fr T) (w177507 : (w651222 (⟨fr'.lam, hl⟩ : w925012 fr T)).toAffine.Point),
        addOrderOf w177507 = N ∧ ((w972207 w177507 : w925012 fr T) : AlgebraicClosure K) = w972207 (fr'.v749107 T) ∧
          ((w281531 w177507 : w925012 fr T) : AlgebraicClosure K) = w281531 (fr'.v749107 T) := by
    intro fr' w681963 hx hy
    have hl : fr'.lam ∈ w925012 fr T := div_mem (sub_mem (w681963 2) (w681963 0)) (sub_mem (w681963 1) (w681963 0))
    obtain ⟨w177507, h1, h2, h3⟩ := w858157 (w925012 fr T) fr' T hl hx hy
    exact ⟨hl, w177507, h1.trans hS.2.1, h2, h3⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at w511102
  rcases w511102 with rfl | rfl | rfl
  · exact key _ he (w809505 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (w809505 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact key _ (fun j => he _) (w809505 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      (w809505 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · exact key _ (fun j => he _)
      (w809505 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      (w809505 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))

theorem w698049 : w328285 := by
  intro K _ _ W _ N T hS fr n hn g hg
  have w081924 : w733392.F.w273014.w157480 := fun K _ _ W _ fr => (w733392.C.w998465 K W fr).2.1
  rw [← InfiniteGalois.fixedField_fixingSubgroup (w646443 W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  have he : ∀ j, σ (fr.e j) = fr.e j := fun j => hσ _ (fr.w976230 j)
  have w496416 : g.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = g := by
    ext i
    rw [Polynomial.coeff_map]
    exact hσ _ (hg i)
  have key : ∀ a, σ (g.eval a) = g.eval (σ a) := fun a => by
    conv_rhs => rw [← w496416]
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (p := g) (σ : AlgebraicClosure K →+* AlgebraicClosure K) a).symm
  have e1 := AddEquiv.map_finsum_mem σ.toRingEquiv.toAddEquiv (fun Q => g.eval (w972207 Q))
    (w733392.F.w273014.w226995 w081924 hS fr hn)
  change σ.toRingEquiv.toAddEquiv (∑ᶠ S ∈ w571884 fr.lam (fr.w915899 N T n), g.eval (w972207 S)) = _
  rw [e1]
  apply finsum_mem_eq_of_bijOn (w733392.F.w273014.conj σ (w733392.F.w273014.w481676 fr σ he))
    (w733392.F.w273014.w566411 w081924 hS fr n σ he)
  intro Q _
  rw [w733392.F.w273014.w496453]
  exact key _

end w733392.F
