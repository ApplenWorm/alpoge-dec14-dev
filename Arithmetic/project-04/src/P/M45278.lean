module
public import P.M48646

@[expose] public section

namespace w387988.w875162.w044109

open w351061 Polynomial WeierstrassCurve

namespace w830807

theorem w781341 {S : Type} [Field S] [Algebra ℚ S] [Algebra S ℂ]
    [IsScalarTower ℚ S ℂ] [Algebra.IsAlgebraic ℚ S] {z : ℂ} (hz : IsIntegral S z) :
    ∃ z' : v864631, (z' : ℂ) = z :=
  ⟨⟨z, mem_algebraicClosure_iff.2 (hz.trans_isAlgebraic (R := ℚ))⟩, rfl⟩

theorem w567343 (W : WeierstrassCurve v864631) (x y : ℂ) (h)
    (h2 : 2 • (.some x y h : (W.map (algebraMap v864631 ℂ)).toAffine.Point) = 0) :
    (∃ x' : v864631, (x' : ℂ) = x) ∧ ∃ y' : v864631, (y' : ℂ) = y := by
  have hneg := eq_neg_of_add_eq_zero_left (by rwa [two_smul] at h2)
  rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hneg
  have hy : 2 * y + algebraMap v864631 ℂ W.a₁ * x + algebraMap v864631 ℂ W.a₃ = 0 := by
    have := hneg.2
    simp only [Affine.negY, map_a₁, map_a₃] at this
    linear_combination this
  have heq := (Affine.equation_iff _ _).1 h.1
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at heq
  set q : v864631[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ with hq
  have w190203 : q ≠ 0 := by
    intro h0
    have := congrArg (coeff · 3) h0
    simp [hq] at this
  have w432456 : aeval x q = 0 := by
    simp only [hq, map_add, map_mul, aeval_C, aeval_X, map_pow, b₂, b₄, b₆, map_ofNat]
    linear_combination (-4 : ℂ) * heq +
      (2 * y + algebraMap v864631 ℂ W.a₁ * x + algebraMap v864631 ℂ W.a₃) * hy
  obtain ⟨x', hx'⟩ := w781341 (S := v864631)
    (isAlgebraic_iff_isIntegral.1 ⟨q, w190203, w432456⟩)
  refine ⟨⟨x', hx'⟩, -(W.a₁ * x' + W.a₃) / 2, ?_⟩
  simp only [IntermediateField.algebraMap_apply] at hy
  have w957186 : ((2 : v864631) : ℂ) = 2 := map_ofNat (algebraMap v864631 ℂ) 2
  push_cast
  rw [hx', w957186]
  linear_combination -hy / 2


theorem w392910 (hU : w778656) (hA : w113605) (W : WeierstrassCurve ℂ)
    (hΔ : W.Δ ≠ 0) (p : ℕ) [NeZero p] :
    ∃ g : ZMod p × ZMod p → W.toAffine.Point, ∀ T, p • T = 0 → T ∈ Set.range g := by
  obtain ⟨L, hL⟩ := hU W hΔ
  obtain ⟨φ, hsurj, w441061, -⟩ := hA W L hL
  refine ⟨fun w085426 => φ ((w085426.1.val * L.ω₁ + w085426.2.val * L.ω₂) / p), fun T hT => ?_⟩
  obtain ⟨z, rfl⟩ := hsurj T
  rw [← map_nsmul, w441061, PeriodPair.mem_lattice] at hT
  obtain ⟨a, b, hab⟩ := hT
  refine ⟨((a : ZMod p), (b : ZMod p)), ?_⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  rw [eq_comm, ← sub_eq_zero, ← map_sub, w441061, PeriodPair.mem_lattice]
  refine ⟨a / p, b / p, ?_⟩
  have ha : (((a : ZMod p).val : ℤ) : ℂ) = ((a % p : ℤ) : ℂ) := by rw [ZMod.val_intCast]
  have hb : (((b : ZMod p).val : ℤ) : ℂ) = ((b % p : ℤ) : ℂ) := by rw [ZMod.val_intCast]
  have ha' : ((a : ℤ) : ℂ) = p * ((a / p : ℤ) : ℂ) + ((a % p : ℤ) : ℂ) := by
    exact_mod_cast (Int.mul_ediv_add_emod a p).symm
  have hb' : ((b : ℤ) : ℂ) = p * ((b / p : ℤ) : ℂ) + ((b % p : ℤ) : ℂ) := by
    exact_mod_cast (Int.mul_ediv_add_emod b p).symm
  push_cast at ha hb
  rw [nsmul_eq_mul] at hab
  rw [ha, hb]
  field_simp
  linear_combination hab - L.ω₁ * ha' - L.ω₂ * hb'

theorem w092398 (hU : w778656) (hA : w113605) (W : WeierstrassCurve ℂ)
    (hΔ : W.Δ ≠ 0) (p : ℕ) [NeZero p] (S : Finset W.toAffine.Point) (hcard : p ^ 2 ≤ S.card)
    (hS : ∀ T ∈ S, p • T = 0) (T : W.toAffine.Point) (hT : p • T = 0) : T ∈ S := by
  classical
  obtain ⟨g, hg⟩ := w392910 hU hA W hΔ p
  have hsub : S ⊆ Finset.univ.image g := fun T' hT' => by
    obtain ⟨w085426, rfl⟩ := hg T' (hS T' hT')
    exact Finset.mem_image_of_mem g (Finset.mem_univ _)
  have hle : (Finset.univ.image g).card ≤ S.card := by
    refine Finset.card_image_le.trans (le_trans ?_ hcard)
    simp [ZMod.card, sq]
  rw [Finset.eq_of_subset_of_card_le hsub hle]
  obtain ⟨w085426, rfl⟩ := hg T hT
  exact Finset.mem_image_of_mem g (Finset.mem_univ _)

noncomputable def w317056 (W : WeierstrassCurve v864631) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {(W.a₁ : ℂ), (W.a₂ : ℂ), (W.a₃ : ℂ), (W.a₄ : ℂ), (W.a₆ : ℂ)}

instance (W : WeierstrassCurve v864631) : FiniteDimensional ℚ (w317056 W) := by
  refine IntermediateField.finiteDimensional_adjoin fun z hz => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact mem_algebraicClosure_iff'.1 (Subtype.prop _)

instance (W : WeierstrassCurve v864631) : NumberField (w317056 W) where

noncomputable def w872354 (W : WeierstrassCurve v864631) : WeierstrassCurve (w317056 W) where
  a₁ := ⟨W.a₁, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₂ := ⟨W.a₂, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₃ := ⟨W.a₃, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₄ := ⟨W.a₄, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₆ := ⟨W.a₆, IntermediateField.subset_adjoin _ _ (by simp)⟩

theorem w108767 (W : WeierstrassCurve v864631) :
    (w872354 W).baseChange ℂ = W.map (algebraMap v864631 ℂ) :=
  rfl

theorem w497963 (hU : w778656) (hA : w113605) (hB : w293809)
    (W : WeierstrassCurve v864631) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hΔ : W.Δ ≠ 0) (x y : ℂ)
    (h : ((w872354 W).baseChange ℂ).toAffine.Nonsingular x y)
    (hP : p • (.some x y h : ((w872354 W).baseChange ℂ).toAffine.Point) = 0) :
    (∃ x' : v864631, (x' : ℂ) = x) ∧ ∃ y' : v864631, (y' : ℂ) = y := by
  classical
  have w870431 : ((w872354 W).baseChange ℂ).Δ ≠ 0 := by
    rw [w108767, map_Δ]
    exact (_root_.map_ne_zero _).2 hΔ
  have w335354 : (w872354 W).Δ ≠ 0 := by
    intro h0
    apply w870431
    rw [baseChange, map_Δ, h0, map_zero]
  obtain ⟨e, ⟨he, -⟩, -⟩ := hB (w317056 W) (w872354 W) p w335354 hp
  let ι : AlgebraicClosure (w317056 W) →ₐ[w317056 W] ℂ := IsAlgClosed.lift
  let S : Finset ((w872354 W).baseChange ℂ).toAffine.Point :=
    Finset.univ.image fun v => Affine.Point.map ι (e v)
  have hcard : p ^ 2 ≤ S.card := by
    rw [Finset.card_image_of_injective (f := fun v => Affine.Point.map ι (e v)) _
      ((Affine.Point.map_injective ι).comp he)]
    simp [ZMod.card]
  have hS : ∀ T ∈ S, p • T = 0 := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨v, rfl⟩
    rw [← map_nsmul, ← map_nsmul, show p • v = 0 by ext i; simp, map_zero, map_zero]
  have hmem := w092398 hU hA _ w870431 p S hcard hS (.some x y h) hP
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  obtain ⟨v, w573381⟩ := hmem
  rcases w000881 : e v with _ | ⟨x₀, y₀, h₀⟩
  · rw [w000881] at w573381
    cases w573381
  · rw [w000881, Affine.Point.map_some, Affine.Point.some.injEq] at w573381
    obtain ⟨rfl, rfl⟩ := w573381
    exact ⟨w781341 ((Algebra.IsIntegral.isIntegral (R := w317056 W) x₀).map ι),
      w781341 ((Algebra.IsIntegral.isIntegral (R := w317056 W) y₀).map ι)⟩

end w830807

open w830807 in
theorem w047262 : w830807 := by
  intro hU hA hB W p x y h hΔ hp hP
  have := Fact.mk hp
  rcases hp.two_le.eq_or_lt with rfl | h3
  · exact w567343 W x y h hP
  · exact w497963 hU hA hB W p h3 hΔ x y h hP


end w387988.w875162.w044109
