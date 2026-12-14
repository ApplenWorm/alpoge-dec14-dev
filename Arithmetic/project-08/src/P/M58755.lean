module
public import P.M36133

@[expose] public section

namespace w439130.v262029.v131027

open w387988 WeierstrassCurve Matrix

namespace w857762

open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K]

abbrev w082584 (K : Type) [Field K] [Algebra ℚ K] : WeierstrassCurve K :=
  w115892.baseChange K

@[simp] lemma w985670 : (w082584 K).a₁ = 0 := by
  simp [w082584, w115892, WeierstrassCurve.baseChange]

@[simp] lemma w119472 : (w082584 K).a₂ = 0 := by
  simp [w082584, w115892, WeierstrassCurve.baseChange]

@[simp] lemma w747584 : (w082584 K).a₃ = 0 := by
  simp [w082584, w115892, WeierstrassCurve.baseChange]

@[simp] lemma w161233 : (w082584 K).a₄ = -1 := by
  simp [w082584, w115892, WeierstrassCurve.baseChange]

@[simp] lemma w867907 : (w082584 K).a₆ = 0 := by
  simp [w082584, w115892, WeierstrassCurve.baseChange]

lemma w295225 {i : K} (hi : i ^ 2 = -1) {x y : K}
    (h : (w082584 K).toAffine.Nonsingular x y) :
    (w082584 K).toAffine.Nonsingular (-x) (i * y) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff] at h ⊢
  simp only [w985670, w119472, w747584, w161233,
    w867907] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨by linear_combination y ^ 2 * hi - h1, ?_⟩
  rcases h2 with h2 | h2
  · left
    intro hc
    exact h2 (by linear_combination hc)
  · right
    intro hc
    exact h2 (by linear_combination (-i) * hc + 2 * y * hi)

def v670033 {i : K} (hi : i ^ 2 = -1) :
    (w082584 K).toAffine.Point → (w082584 K).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (-x) (i * y) (w295225 hi h)

lemma w927809 {i : K} (hi : i ^ 2 = -1) (x₁ x₂ y₁ y₂ : K) :
    (w082584 K).toAffine.slope (-x₁) (-x₂) (i * y₁) (i * y₂) =
      -i * (w082584 K).toAffine.slope x₁ x₂ y₁ y₂ := by
  have w802658 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  unfold Affine.slope
  simp only [Affine.negY, w985670, w119472, w747584,
    w161233, neg_inj, zero_mul, sub_zero, mul_zero]
  by_cases hx : x₁ = x₂
  · by_cases hy : y₁ = -y₂
    · simp [hx, hy]
    · have hy' : i * y₁ ≠ -(i * y₂) := by
        intro hc
        exact hy (by simpa [← mul_neg, w802658] using hc)
      simp only [hx, ite_true, hy, hy', ite_false]
      rw [show i * y₁ - -(i * y₁) = i * (y₁ - -y₁) by ring]
      by_cases h0 : y₁ - -y₁ = 0
      · simp [h0]
      · field_simp
        rw [hi]
        ring
  · have hx' : -x₁ - -x₂ ≠ 0 := by
      intro hc
      exact hx (by linear_combination -hc)
    have hx'' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    simp only [hx, ite_false]
    field_simp
    ring


lemma w422943 {i : K} (hi : i ^ 2 = -1) (P Q : (w082584 K).toAffine.Point) :
    v670033 hi (P + Q) = v670033 hi P + v670033 hi Q := by
  have w802658 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = (w082584 K).toAffine.negY x₂ y₂
  · have hxy' : -x₁ = -x₂ ∧ i * y₁ = (w082584 K).toAffine.negY (-x₂) (i * y₂) := by
      simp only [Affine.negY, w985670, w747584] at hxy ⊢
      exact ⟨by rw [hxy.1], by rw [hxy.2]; ring⟩
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    exact (Affine.Point.add_of_Y_eq hxy'.1 hxy'.2).symm
  · have hxy' : ¬(-x₁ = -x₂ ∧ i * y₁ = (w082584 K).toAffine.negY (-x₂) (i * y₂)) := by
      simp only [Affine.negY, w985670, w747584] at hxy ⊢
      rintro ⟨h1, h2⟩
      exact hxy ⟨neg_inj.mp h1, mul_left_cancel₀ w802658 (by linear_combination h2)⟩
    rw [Affine.Point.add_some hxy]
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, w927809 hi]
    simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, w985670,
      w119472, w747584]
    constructor
    · linear_combination (-(w082584 K).toAffine.slope x₁ x₂ y₁ y₂ ^ 2) * hi
    · linear_combination (-(i * (w082584 K).toAffine.slope x₁ x₂ y₁ y₂ ^ 3)) * hi

noncomputable def w675373 {i : K} (hi : i ^ 2 = -1) :
    (w082584 K).toAffine.Point →+ (w082584 K).toAffine.Point :=
  AddMonoidHom.mk' (v670033 hi) (w422943 hi)

lemma w936234 {i : K} (hi : i ^ 2 = -1) (P : (w082584 K).toAffine.Point) :
    v670033 hi (v670033 hi P) = -P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp only [Affine.negY, w985670, w747584]
    exact ⟨neg_neg x, by linear_combination y * hi⟩

lemma w466990 {i : K} (hi : i ^ 2 = -1) (hi' : (-i) ^ 2 = -1)
    (P : (w082584 K).toAffine.Point) : v670033 hi' P = -v670033 hi P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp only [Affine.negY, w985670, w747584]
    exact ⟨trivial, by ring⟩

lemma w809697 {i j : K} (hi : i ^ 2 = -1) (hj : j ^ 2 = -1) (hij : i = j)
    (P : (w082584 K).toAffine.Point) : v670033 hi P = v670033 hj P := by
  subst hij
  rfl

lemma w263509 {i : AlgebraicClosure ℚ} (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hi : i ^ 2 = -1) : σ i ^ 2 = -1 := by
  rw [← map_pow, hi, map_neg, map_one]

lemma w304342 (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) {i : AlgebraicClosure ℚ}
    (hi : i ^ 2 = -1) (P : w316265 w115892) :
    w465311 w115892 σ (v670033 hi P) =
      v670033 (w263509 σ hi) (w465311 w115892 σ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    exact ⟨map_neg _ _, map_mul _ _ _⟩

lemma w160598 (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) : ∃ s : ℤˣ, ∀ P : w316265 w115892,
      w465311 w115892 σ (v670033 hi P) =
        (s : ℤ) • v670033 hi (w465311 w115892 σ P) := by
  have h : (σ i - i) * (σ i + i) = 0 := by linear_combination w263509 σ hi - hi
  rcases mul_eq_zero.mp h with h | h
  · refine ⟨1, fun P => ?_⟩
    rw [w304342, w809697 _ hi (sub_eq_zero.mp h), Units.val_one, one_zsmul]
  · refine ⟨-1, fun P => ?_⟩
    rw [w304342, w809697 _ (by rw [neg_sq, hi]) (eq_neg_of_add_eq_zero_left h),
      w466990 hi, Units.val_neg, Units.val_one, neg_one_zsmul]

variable {p : ℕ} [Fact p.Prime]

lemma w649102 {A : Type} [AddCommGroup A] (e : (Fin 2 → ZMod p) →+ A) (c : ZMod p)
    (v : Fin 2 → ZMod p) : e (c • v) = c.val • e v := by
  rw [← map_nsmul]
  congr 1
  ext k
  simp [nsmul_eq_mul]

lemma w638511 {e : (Fin 2 → ZMod p) →+ w316265 w115892}
    (he : w900482 w115892 p e)
    (f : w316265 w115892 →+ w316265 w115892) (a : Fin 2 → ZMod p) :
    ∃ b, e b = f (e a) := by
  have hpa : p • a = 0 := by
    ext k
    simp [nsmul_eq_mul]
  exact AddMonoidHom.mem_range.mp (he.2 _ (by rw [← map_nsmul, ← map_nsmul, hpa, map_zero, map_zero]))

noncomputable def w823589 {e : (Fin 2 → ZMod p) →+ w316265 w115892}
    (he : w900482 w115892 p e)
    (f : w316265 w115892 →+ w316265 w115892) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of fun k => (w638511 he f (Pi.single k 1)).choose

lemma w597328 {e : (Fin 2 → ZMod p) →+ w316265 w115892}
    (he : w900482 w115892 p e)
    (f : w316265 w115892 →+ w316265 w115892) (a : Fin 2 → ZMod p) :
    e (a ᵥ* w823589 he f) = f (e a) := by
  have ha : a = a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have w513829 : a ᵥ* w823589 he f = a 0 • w823589 he f 0 + a 1 • w823589 he f 1 := by
    ext k
    simp [vecMul, dotProduct, Fin.sum_univ_two]
  have w908846 : ∀ k, e (w823589 he f k) = f (e (Pi.single k 1)) :=
    fun k => (w638511 he f (Pi.single k 1)).choose_spec
  rw [show f (e a) = f (e (a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1)) by rw [← ha], w513829,
    map_add, w649102, w649102, w908846, w908846, map_add, w649102, w649102,
    map_add, map_nsmul, map_nsmul]

lemma w081355 {e : (Fin 2 → ZMod p) →+ w316265 w115892}
    (he : w900482 w115892 p e) {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) :
    w823589 he (w675373 hi) * w823589 he (w675373 hi) = -1 := by
  have key : ∀ a, a ᵥ* (w823589 he (w675373 hi) * w823589 he (w675373 hi)) = -a := by
    intro a
    apply he.1
    rw [← vecMul_vecMul, w597328, w597328, map_neg]
    exact w936234 hi _
  ext k l
  have hk := congrFun (key (Pi.single k 1)) l
  rw [single_one_vecMul] at hk
  fin_cases k <;> fin_cases l <;> simpa using hk

lemma w100152 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : J * J = -1)
    (hp : p % 4 = 3) : w903213 J := by
  have hsq : ∀ t : ZMod p, t ^ 2 + 1 ≠ 0 := by
    intro t ht
    exact (ZMod.exists_sq_eq_neg_one_iff.not.mpr (by omega)) ⟨t, by linear_combination -ht⟩
  have w783849 := congrFun (congrFun w513829 0) 0
  have w254759 := congrFun (congrFun w513829 0) 1
  have w754179 := congrFun (congrFun w513829 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at w783849 w254759 w754179
  have w592256 : J 0 0 + J 1 1 = 0 := by
    by_contra w713276
    have hb : J 0 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination w254759 : J 0 1 * (J 0 0 + J 1 1) = 0)).resolve_right w713276
    have hc : J 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination w754179 : J 1 0 * (J 0 0 + J 1 1) = 0)).resolve_right w713276
    exact hsq (J 0 0) (by rw [hb] at w783849; linear_combination w783849)
  refine ⟨by rw [trace_fin_two]; exact w592256, fun t ht => hsq t ?_⟩
  rw [det_fin_two] at ht
  linear_combination ht + w783849 - J 0 0 * w592256

lemma w772946 (hp : p % 4 = 3)
    {e : (Fin 2 → ZMod p) →+ w316265 w115892} (he : w900482 w115892 p e)
    {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) : w158996 w115892 p := by
  refine ⟨e, w823589 he (w675373 hi), he,
    w100152 (w081355 he hi) hp, fun σ => ?_⟩
  obtain ⟨s, hs⟩ := w160598 σ hi
  refine ⟨s, fun a b hab => ?_⟩
  rw [w597328, w597328]
  change w465311 _ σ (v670033 hi (e a)) = _ • v670033 hi (e b)
  rw [hs, hab]

end w857762

theorem w979721 : w030881 := by
  intro hT p hp w431311
  have : Fact p.Prime := ⟨hp⟩
  have hΔ : w115892.Δ ≠ 0 := by
    norm_num [w115892, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  obtain ⟨e, he, -⟩ := hT ℚ w115892 p hΔ (by omega)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) (by norm_num : 0 < 2)
  exact w857762.w772946 w431311 he hi

end w439130.v262029.v131027
