module
public import P.M73945

@[expose] public section

namespace w387988

open w351061 PowerSeries WeierstrassCurve
open scoped Classical

section Maps

variable {K L : Type} [Field K] [Field L]

private noncomputable def w700669 (f : K →+* L) : LaurentSeries K →+* LaurentSeries L where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom

private theorem w521625 (f : K →+* L) (x : LaurentSeries K) (n : ℤ) :
    (w700669 f x).coeff n = f (x.coeff n) := rfl

private theorem w350938 (f : K →+* L) : Function.Injective (w700669 f) := by
  intro x y h
  ext n
  have h' := congrArg (fun z : LaurentSeries L ↦ z.coeff n) h
  simp only [w521625] at h'
  exact f.injective h'

private theorem w960292 (f : K →+* L) (x : K⟦X⟧) :
    w700669 f (HahnSeries.ofPowerSeries ℤ K x) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map f x) := by
  ext n
  rw [w521625]
  rcases lt_or_ge n 0 with hn | hn
  · simp [PowerSeries.coeff_coe, hn]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map]

private theorem w013701 (f : K →+* L) :
    w700669 f (HahnSeries.single 1 1) = HahnSeries.single 1 1 := by
  ext n
  rw [w521625, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem w786205 (f : K →+* L) (s : LaurentSeries K) (P : Polynomial K) :
    w700669 f (Polynomial.aeval s P) = Polynomial.aeval (w700669 f s) (P.map f) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  refine RingHom.ext fun c ↦ ?_
  simp only [RingHom.coe_comp, Function.comp_apply, HahnSeries.algebraMap_apply',
    w960292]
  congr 1
  simp

private theorem w530831 {A B : Type} [CommRing A] [CommRing B] (F : A →+* B) (j₀ : ℤ)
    (t : A) : (w362772 j₀ t).map F = w362772 j₀ (F t) := by
  unfold w362772
  split_ifs <;> ext <;>
    simp only [neg_mul, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_mul, neg_inj] <;>
    rw [map_ofNat]

private theorem w472031 (f : K →+* L) (j₀ : ℤ) :
    (w529820 K j₀).map (w700669 f) = w529820 L j₀ := by
  change (w362772 j₀ _).map _ = w362772 j₀ _
  rw [w530831, w013701]

private theorem v754637 (f : K →+* L) (ψ : K⟦X⟧) :
    derivative (PowerSeries.map f ψ) = PowerSeries.map f (derivative ψ) := by
  ext n
  simp [coeff_derivative, PowerSeries.coeff_map]

end Maps

section Points

variable {A B : Type} [Field A] [Field B]

private noncomputable def w535413 (F : A →+* B) (W : WeierstrassCurve A) :
    W.toAffine.Point →+ (W.map F).toAffine.Point :=
  letI : Algebra A B := F.toAlgebra
  Affine.Point.map (W' := W) (S := A) (Algebra.ofId A B)

private theorem w283609 (F : A →+* B) (W : WeierstrassCurve A) {x y : A}
    (h : W.toAffine.Nonsingular x y) (h' : (W.map F).toAffine.Nonsingular (F x) (F y)) :
    w535413 F W (Affine.Point.some x y h) = Affine.Point.some (F x) (F y) h' := rfl

private theorem w656117 (F : A →+* B) (W : WeierstrassCurve A) :
    Function.Injective (w535413 F W) := by
  let _ : Algebra A B := F.toAlgebra
  exact Affine.Point.map_injective (W' := W) (S := A) (Algebra.ofId A B)

private theorem w915457 (F : A →+* B) (W : WeierstrassCurve A) (P : W.toAffine.Point)
    (i : Fin 2) : (w535413 F W P).xRep i = F (P.xRep i) := by
  rcases P with _ | ⟨x, y, h⟩
  · change (w535413 F W 0).xRep i = F ((0 : W.toAffine.Point).xRep i)
    rw [map_zero, Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    fin_cases i <;> simp
  · rw [w283609 F W h ((Affine.map_nonsingular _ F.injective x y).mpr h),
      Affine.Point.xRep_some, Affine.Point.xRep_some]
    fin_cases i <;> simp

private noncomputable def w094734 (F : A →+* B) {W : WeierstrassCurve A}
    {W' : WeierstrassCurve B} (hW : W.map F = W') : W.toAffine.Point →+ W'.toAffine.Point := by
  subst hW
  exact w535413 F W

private theorem w310413 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') {x y : A} (h : W.toAffine.Nonsingular x y)
    (h' : W'.toAffine.Nonsingular (F x) (F y)) :
    w094734 F hW (Affine.Point.some x y h) = Affine.Point.some (F x) (F y) h' := by
  subst hW
  rfl

private theorem w687856 (F : A →+* B) {W : WeierstrassCurve A}
    {W' : WeierstrassCurve B} (hW : W.map F = W') : Function.Injective (w094734 F hW) := by
  subst hW
  exact w656117 F W

private theorem w061871 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') (P : W.toAffine.Point) (i : Fin 2) :
    (w094734 F hW P).xRep i = F (P.xRep i) := by
  subst hW
  exact w915457 F W P i

private theorem w856474 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') : F (w420111 W) = w420111 W' := by
  subst hW
  simp only [w420111, map_div₀, map_pow, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

private theorem w230331 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') (p : ℕ) (P : W.toAffine.Point) :
    F (w213862 W p P) = w213862 W' p (w094734 F hW P) := by
  subst hW
  have hk : ∀ k : ℕ, k • w094734 F rfl P = w094734 F rfl (k • P) :=
    fun k ↦ (map_nsmul _ k P).symm
  simp only [w213862, w546650, w526547, hk, w061871, WeierstrassCurve.map_c₄,
    WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    WeierstrassCurve.map_Δ, map_div₀, map_mul, map_pow, map_sum, map_prod, map_add, map_ofNat]

end Points

section Transfer

variable {K L : Type} [Field K] [Field L]

private theorem w263445 (f : K →+* L) (p : ℕ) (j₀ a b l : ℤ) (θ : K) :
    w036597 p j₀ a b l (f θ) ↔ w036597 p j₀ a b l θ := by
  have h₁ : f θ ^ 2 + 1 = f (θ ^ 2 + 1) := by simp
  have h₂ : f θ ^ 2 + f θ + 1 = f (θ ^ 2 + θ + 1) := by simp
  simp only [w036597, h₁, h₂, map_eq_zero_iff f f.injective]

private theorem w271108 (f : K →+* L) (j₀ : ℤ) (θ x : K) :
    w551388 j₀ (f θ) (f x) = f (w551388 j₀ θ x) := by
  unfold w551388
  split_ifs <;> simp

private def w344769 {R : Type} [CommRing R] (φ x y : R⟦X⟧) : Prop :=
  (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
      (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
    derivative φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) =
    derivative φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

private theorem w827382 (f : K →+* L) (φ x y : K⟦X⟧) :
    w344769 (PowerSeries.map f φ) (PowerSeries.map f x) (PowerSeries.map f y) ↔
      w344769 φ x y := by
  refine Iff.trans ?_ (PowerSeries.map_injective f f.injective).eq_iff
  simp only [w344769, map_mul, map_sub, map_add, map_pow, map_ofNat, v754637]

private theorem w114191 (f : K →+* L) (j u : K) (φ : K⟦X⟧) :
    w650034 (f j) (f u) (PowerSeries.map f φ) ↔ w650034 j u φ := by
  have hx : PowerSeries.map f (C j + X) = C (f j) + X := by simp
  have hy : PowerSeries.map f (C j + φ) = C (f j) + PowerSeries.map f φ := by simp
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        coeff_zero_eq_constantCoeff_apply] at h₀
      exact (map_eq_zero_iff f f.injective).mp h₀
    · rw [PowerSeries.coeff_map] at h₁
      exact f.injective h₁
    · rintro x y rfl rfl
      exact (w827382 f φ _ _).mp (h₂ _ _ hx hy)
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        coeff_zero_eq_constantCoeff_apply, h₀, map_zero]
    · rw [PowerSeries.coeff_map, h₁]
    · rintro x y rfl rfl
      have h := (w827382 f φ (C j + X) (C j + φ)).mpr (h₂ _ _ rfl rfl)
      rwa [hx, hy] at h

private noncomputable abbrev w459494 (f : K →+* L) (j₀ : ℤ) :
    (w529820 K j₀).toAffine.Point →+ (w529820 L j₀).toAffine.Point :=
  w094734 (w700669 f) (w472031 f j₀)

private theorem w023913 (f : K →+* L) (p : ℕ) (j₀ : ℤ)
    (T : (w529820 K j₀).toAffine.Point) (φ : K⟦X⟧) (μ : ℕ) :
    w700669 f (w213862 (w529820 K j₀) p T - j₀ -
        Polynomial.aeval (w420111 (w529820 K j₀) - j₀) (trunc μ φ)) =
      w213862 (w529820 L j₀) p (w459494 f j₀ T) - j₀ -
        Polynomial.aeval (w420111 (w529820 L j₀) - j₀) (trunc μ (PowerSeries.map f φ)) := by
  rw [map_sub, map_sub, map_intCast, w230331, w786205, map_sub, map_intCast,
    w856474 (w700669 f) (w472031 f j₀), trunc_map]

private theorem w613260 (f : K →+* L) (j₀ : ℤ) (g : K⟦X⟧) (μ : ℕ) :
    w700669 f ((w420111 (w529820 K j₀) - j₀) ^ μ * HahnSeries.ofPowerSeries ℤ K g) =
      (w420111 (w529820 L j₀) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L (PowerSeries.map f g) := by
  rw [map_mul, map_pow, map_sub, map_intCast, w856474 (w700669 f) (w472031 f j₀),
    w960292]

private theorem w763446 (f : K →+* L) (p : ℕ) (j₀ : ℤ)
    (T : (w529820 K j₀).toAffine.Point) (φ : K⟦X⟧) (h : w614140 p j₀ T φ) :
    w614140 p j₀ (w459494 f j₀ T) (PowerSeries.map f φ) := by
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply, h.1, map_zero]
  · obtain ⟨g, hg⟩ := h.2 μ
    exact ⟨PowerSeries.map f g, by rw [← w023913, ← w613260, hg]⟩

private theorem w149605 (f : K →+* L) (j₀ : ℤ)
    (T : (w529820 K j₀).toAffine.Point) (k : ℕ) :
    (k • w459494 f j₀ T).xRep 0 = w700669 f ((k • T).xRep 0) := by
  rw [← map_nsmul, w061871]

end Transfer


section Descent

variable {K L : Type} [Field K] [Field L]

private theorem w238348 (f : K →+* L) (z : K⟦X⟧) :
    constantCoeff (PowerSeries.map f z) = f (constantCoeff z) := by
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply]

private theorem w762631 (K₀ : Subfield K) (x : LaurentSeries K)
    (hx : ∀ n, x.coeff n ∈ K₀) : ∃ z : LaurentSeries K₀, w700669 K₀.subtype z = x :=
  ⟨{ coeff := fun n ↦ ⟨x.coeff n, hx n⟩
     isPWO_support' := x.isPWO_support.mono fun _ hn h ↦ hn (Subtype.ext h) }, by ext; rfl⟩

private theorem w461223 (K₀ : Subfield K) (x : K⟦X⟧) (hx : ∀ n, coeff n x ∈ K₀) :
    ∃ z : K₀⟦X⟧, PowerSeries.map K₀.subtype z = x :=
  ⟨PowerSeries.mk fun n ↦ ⟨coeff n x, hx n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

end Descent

theorem w567630 : w212615 := by
  intro w246726 hC K _ _ p j₀ a b l θ T x₁ w777010 φ hp w729210 w691869 hT hx₁ w250994 hc w751357
  rcases T with _ | ⟨x, y, hxy⟩
  · exact absurd (hT.symm.trans addOrderOf_zero) hp.ne_one
  choose g hg using w751357.2
  obtain ⟨K₀, hθ, hx, hy, w991051, w793869, w584886, hgm, hK₀⟩ : ∃ K₀ : Subfield K, θ ∈ K₀ ∧
      (∀ n, x.coeff n ∈ K₀) ∧ (∀ n, y.coeff n ∈ K₀) ∧ (∀ n, coeff n x₁ ∈ K₀) ∧
      (∀ n, coeff n w777010 ∈ K₀) ∧ (∀ n, coeff n φ ∈ K₀) ∧ (∀ μ n, coeff n (g μ) ∈ K₀) ∧
      Countable K₀ := by
    let S : Set K := insert θ (Set.range x.coeff ∪ Set.range y.coeff ∪ Set.range (coeff · x₁) ∪
      Set.range (coeff · w777010) ∪ Set.range (coeff · φ) ∪
      Set.range fun q : ℕ × ℕ ↦ coeff q.2 (g q.1))
    have hS : S.Countable :=
      ((((((Set.countable_range _).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)).insert θ
    refine ⟨Subfield.closure S, Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]), fun n ↦ Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]), fun n ↦ Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]),
      fun μ n ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨(μ, n), rfl⟩)), ?_⟩
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr hS) le_rfl)
  have : CharZero K₀ := K₀.subtype.charZero
  obtain ⟨e⟩ := w246726 K₀
  obtain ⟨w930615, rfl⟩ : ∃ w930615 : K₀, K₀.subtype w930615 = θ := ⟨⟨θ, hθ⟩, rfl⟩
  obtain ⟨x₀, rfl⟩ := w762631 K₀ x hx
  obtain ⟨y₀, rfl⟩ := w762631 K₀ y hy
  obtain ⟨w647404, rfl⟩ := w461223 K₀ x₁ w991051
  obtain ⟨w332197, rfl⟩ := w461223 K₀ w777010 w793869
  obtain ⟨φ₀, rfl⟩ := w461223 K₀ φ w584886
  choose g₀ hg₀ using fun μ ↦ w461223 K₀ (g μ) (hgm μ)
  have h₀ : (w529820 K₀ j₀).toAffine.Nonsingular x₀ y₀ := by
    refine (Affine.map_nonsingular _ (w350938 K₀.subtype) x₀ y₀).mp ?_
    have hxy' := hxy
    rw [← w472031 K₀.subtype j₀] at hxy'
    exact hxy'
  set T₀ : (w529820 K₀ j₀).toAffine.Point := Affine.Point.some x₀ y₀ h₀
  have w414016 : w459494 K₀.subtype j₀ T₀ = Affine.Point.some _ _ hxy :=
    w310413 _ _ h₀ hxy
  rw [← w414016] at hT hx₁ w250994 hg
  have hT₀ : addOrderOf T₀ = p :=
    (addOrderOf_injective _ (w687856 _ _) T₀).symm.trans hT
  have w735132 : T₀.xRep 0 = HahnSeries.ofPowerSeries ℤ K₀ w647404 := w350938 K₀.subtype
    (by rw [w960292, ← hx₁, w061871])
  have w279890 : (l • T₀).xRep 0 = HahnSeries.ofPowerSeries ℤ K₀ w332197 :=
    w350938 K₀.subtype (by rw [w960292, ← w250994, w149605])
  have hc₀ : constantCoeff w332197 = w551388 j₀ w930615 (constantCoeff w647404) := by
    apply K₀.subtype.injective
    rw [← w271108, ← w238348, ← w238348]
    exact hc
  have w968570 : w036597 p j₀ a b l w930615 := (w263445 K₀.subtype p j₀ a b l w930615).mp w691869
  have w750294 : w614140 p j₀ T₀ φ₀ := by
    refine ⟨K₀.subtype.injective ?_, fun μ ↦ ⟨g₀ μ, w350938 K₀.subtype ?_⟩⟩
    · rw [map_zero, ← w238348]
      exact w751357.1
    · rw [w023913, w613260, hg₀]
      exact hg μ
  have w636541 := hC p j₀ a b l (e w930615) (w459494 e j₀ T₀) (PowerSeries.map e w647404)
    (PowerSeries.map e w332197) (PowerSeries.map e φ₀) hp w729210
    ((w263445 e p j₀ a b l w930615).mpr w968570)
    ((addOrderOf_injective _ (w687856 _ _) T₀).trans hT₀)
    (by rw [w061871, w735132, w960292])
    (by rw [w149605, w279890, w960292])
    (by rw [w238348, w238348, hc₀, w271108])
    (w763446 e p j₀ T₀ φ₀ w750294)
  rw [PowerSeries.coeff_map, ← map_intCast e j₀] at w636541
  rw [PowerSeries.coeff_map, ← map_intCast K₀.subtype j₀]
  exact (w114191 K₀.subtype _ _ _).mpr ((w114191 e _ _ _).mp w636541)

end w387988
