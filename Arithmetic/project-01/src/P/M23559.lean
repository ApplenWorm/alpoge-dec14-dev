import Mathlib
import P.M56058
import P.M22680
import P.M49594
import P.M81519
import P.M28102
import P.M10295

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.L.w939131

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 w223984 : L) (hx : x1 ∈ O) (hy : w223984 ∈ O)

theorem w301028 : IsLocalRing (w617383 O x1 w223984 hx hy) :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime (w485854 O x1 w223984 hx hy)))

theorem w736456 : IsScalarTower O (MvPolynomial (Fin 2) O) (w617383 O x1 w223984 hx hy) :=
  inferInstanceAs (IsScalarTower O (MvPolynomial (Fin 2) O) (Localization.AtPrime (w485854 O x1 w223984 hx hy)))

theorem w218338 (q : MvPolynomial (Fin 2) O) :
    w804643 O x1 w223984 hx hy (algebraMap (MvPolynomial (Fin 2) O) (w617383 O x1 w223984 hx hy) q) = w801414 O x1 w223984 hx hy q :=
  IsLocalization.lift_eq _ _

theorem w421792 : ((w804643 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy) : O) : L) = x1 := by
  rw [v395442, w218338, w801414, MvPolynomial.eval_X]; rfl

theorem w929477 : ((w804643 O x1 w223984 hx hy (w989778 O x1 w223984 hx hy) : O) : L) = w223984 := by
  rw [w989778, w218338, w801414, MvPolynomial.eval_X]; rfl

theorem w212565 (u : w617383 O x1 w223984 hx hy) (hu : IsUnit (w804643 O x1 w223984 hx hy u)) : IsUnit u := by
  have := w301028 O x1 w223984 hx hy
  by_contra hn
  have hm : u ∈ IsLocalRing.maximalIdeal (w617383 O x1 w223984 hx hy) := hn
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (w485854 O x1 w223984 hx hy) (w617383 O x1 w223984 hx hy)] at hm
  have hle : Ideal.map (algebraMap (MvPolynomial (Fin 2) O) (w617383 O x1 w223984 hx hy)) (w485854 O x1 w223984 hx hy) ≤
      RingHom.ker ((IsLocalRing.residue O).comp (w804643 O x1 w223984 hx hy)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, w218338]
    exact hq
  have h0 := hle hm
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff] at h0
  exact h0 hu

end Ring

theorem w094015 {A E : Type} [CommRing A] [Field E] (α : A →+* E) (u : A) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem w619484 {A : Type} [CommRing A] (u : A) (hu : IsUnit u) : IsUnit (Ring.inverse u) := by
  obtain ⟨v, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact Units.isUnit _

theorem w880910 {A : Type} [CommRing A] (d : Derivation ℤ A A) (u : A) (hu : IsUnit u) :
    d (Ring.inverse u) = -(Ring.inverse u) ^ 2 * d u := by
  have h := congrArg d (Ring.mul_inverse_cancel u hu)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  have hi := Ring.inverse_mul_cancel u hu
  linear_combination (Ring.inverse u) * h - d (Ring.inverse u) * hi

def w372889 {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A) (α : A →+* L) :
    A →+* PowerSeries L where
  toFun := w733392.G.w015023 D α
  map_one' := by
    obtain ⟨Φ, hΦ⟩ := (w733392.G.w729725 A L D α).1
    rw [← hΦ, map_one]
  map_mul' a b := by
    obtain ⟨Φ, hΦ⟩ := (w733392.G.w729725 A L D α).1
    simp only [← hΦ, map_mul]
  map_zero' := by
    obtain ⟨Φ, hΦ⟩ := (w733392.G.w729725 A L D α).1
    rw [← hΦ, map_zero]
  map_add' a b := by
    obtain ⟨Φ, hΦ⟩ := (w733392.G.w729725 A L D α).1
    simp only [← hΦ, map_add]

theorem w996570 {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A)
    (α : A →+* L) (b : A) : w372889 D α b = w733392.G.w015023 D α b := rfl

theorem w593584 {R : Type*} [CommRing R] (l u : R) : (w971688 l).eval u = u * (u - 1) * (u - l) := by
  simp [w971688]

theorem w749016 {R : Type*} [CommRing R] (l u : R) :
    (derivative (w971688 l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [w971688, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

theorem w667904 {E : Type} [Field E] (l u : E) : (w733392.f l).eval u = u * (u - 1) * (u - l) := by
  simp [w733392.f]

theorem w064613 {E : Type} [Field E] (l u : E) :
    (derivative (w733392.f l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [w733392.f, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

end

end w733392.L.w939131

namespace w733392.L.w939131

open Polynomial WeierstrassCurve.Affine

noncomputable section

section w023392

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 w223984 : L) (hx : x1 ∈ O) (hy : w223984 ∈ O)

theorem w917672 {E : Type} [Field E] [DecidableEq E] (α : w617383 O x1 w223984 hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (w557215 : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (w651222 (α (w053395 O x1 w223984 hx hy))).toAffine.Nonsingular (α (v395442 O x1 w223984 hx hy))
          (α (w989778 O x1 w223984 hx hy)))
        (hi : (w651222 (α (w053395 O x1 w223984 hx hy))).toAffine.Nonsingular (α (w265440 O x1 w223984 hx hy i).1)
          (α (w265440 O x1 w223984 hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : w617383 O x1 w223984 hx hy)) (hu2 : IsUnit (2 : w617383 O x1 w223984 hx hy))
    (w506213 : IsUnit (N : w617383 O x1 w223984 hx hy))
    (hul : IsUnit (2 * w053395 O x1 w223984 hx hy * (w053395 O x1 w223984 hx hy - 1)))
    (h1 : (w651222 (α (w053395 O x1 w223984 hx hy))).toAffine.Nonsingular (α (v395442 O x1 w223984 hx hy)) (α (w989778 O x1 w223984 hx hy)))
    (w472461 : addOrderOf (Point.some _ _ h1) = N) (i : Fin 5) :
    α (w380183 O x1 w223984 hx hy N i) = w219778 (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) i := by
  have hpos : 0 < N := by omega
  have hxi : ∀ i ∈ Finset.Ioo 0 N,
      w972207 (i • Point.some _ _ h1) = α (w265440 O x1 w223984 hx hy i).1 := by
    intro i hi
    rw [Finset.mem_Ioo] at hi
    obtain ⟨w860464, hi', he⟩ := w557215 i hi.1 hi.2
    have w681963 : i • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
    rw [w681963]
    rfl
  have hC : w571884 (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) =
      ((Finset.Ioo 0 N).image (fun i => i • Point.some _ _ h1) : Set _) := by
    ext T
    simp only [w571884, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_Ioo]
    constructor
    · rintro ⟨hT, w404670⟩
      have hfin : IsOfFinAddOrder (Point.some _ _ h1) := by rw [← addOrderOf_pos_iff]; omega
      rw [hfin.mem_zmultiples_iff_mem_range_addOrderOf, w472461] at hT
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hT
      refine ⟨k, ⟨?_, Finset.mem_range.1 hk⟩, rfl⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at w404670
      · exact h0
    · rintro ⟨k, ⟨w532320, w844260⟩, rfl⟩
      refine ⟨AddSubgroup.nsmul_mem_zmultiples _ k, ?_⟩
      obtain ⟨w860464, hi', he⟩ := w557215 k w532320 w844260
      have w681963 : k • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
      rw [w681963]
      exact Point.some_ne_zero _
  have hsum : ∀ φ : (w651222 (α (w053395 O x1 w223984 hx hy))).toAffine.Point → E,
      ∑ᶠ T ∈ w571884 (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)), φ T =
        ∑ i ∈ Finset.Ioo 0 N, φ (i • Point.some _ _ h1) := by
    intro φ
    rw [hC, finsum_mem_coe_finset, Finset.sum_image]
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Ioo] at hi hj
    exact nsmul_injOn_Iio_addOrderOf (x := Point.some _ _ h1) (by rw [Set.mem_Iio, w472461]; exact hi.2)
      (by rw [Set.mem_Iio, w472461]; exact hj.2) hij
  have hsx : α (∑ i ∈ Finset.Ioo 0 N, (w265440 O x1 w223984 hx hy i).1) = w986635 (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, w986635, hsum]
    exact Finset.sum_congr rfl fun i hi => (hxi i hi).symm
  have w038255 : α (∑ i ∈ Finset.Ioo 0 N, w095404 O x1 w223984 hx hy (w265440 O x1 w223984 hx hy i).1) = v379739 (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, v379739, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, w095404, w749016, w064613]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have w342257 : α (∑ i ∈ Finset.Ioo 0 N, (2 * (w971688 (w053395 O x1 w223984 hx hy)).eval (w265440 O x1 w223984 hx hy i).1 +
      (w265440 O x1 w223984 hx hy i).1 * w095404 O x1 w223984 hx hy (w265440 O x1 w223984 hx hy i).1)) = v405800 (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, v405800, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, w095404, w749016, w064613, w593584, w667904]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have hn : ((v121985 (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) : ℕ) : E) = (N : E) := by
    rw [v121985, Nat.card_zmultiples, w472461]
  have w869122 : α (Ring.inverse 3) = (3 : E)⁻¹ := by rw [w094015 α _ hu3, map_ofNat]
  have w833355 : α (Ring.inverse 27) = (27 : E)⁻¹ := by
    rw [w094015 α _ (by convert hu3.pow 3 using 1; norm_num), map_ofNat]
  have w660186 : α (Ring.inverse (N : w617383 O x1 w223984 hx hy)) = (N : E)⁻¹ := by
    rw [w094015 α _ w506213, map_natCast]
  have w536666 : α (Ring.inverse (9 * (N : w617383 O x1 w223984 hx hy) ^ 2)) = (9 * (N : E) ^ 2)⁻¹ := by
    rw [w094015 α _ ((by convert hu3.pow 2 using 1; norm_num : IsUnit (9 : w617383 O x1 w223984 hx hy)).mul (w506213.pow 2))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have w264240 : α (Ring.inverse (2 * (N : w617383 O x1 w223984 hx hy) ^ 3)) = (2 * (N : E) ^ 3)⁻¹ := by
    rw [w094015 α _ (hu2.mul (w506213.pow 3))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have w425870 : α (Ring.inverse (2 * w053395 O x1 w223984 hx hy * (w053395 O x1 w223984 hx hy - 1))) = (2 * α (w053395 O x1 w223984 hx hy) * (α (w053395 O x1 w223984 hx hy) - 1))⁻¹ := by
    rw [w094015 α _ hul]
    simp only [map_mul, map_sub, map_ofNat, map_one]
  fin_cases i
  · rfl
  · show α (Ring.inverse (2 * w053395 O x1 w223984 hx hy * (w053395 O x1 w223984 hx hy - 1))) = w733392.a (α (w053395 O x1 w223984 hx hy))
    rw [w425870, w733392.a, one_div]
  · show α (((-(1 + w053395 O x1 w223984 hx hy)) * Ring.inverse 3 - ∑ i ∈ Finset.Ioo 0 N, (w265440 O x1 w223984 hx hy i).1) *
        Ring.inverse (N : w617383 O x1 w223984 hx hy) + w053395 O x1 w223984 hx hy) = w733392.P (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_add, map_mul, map_sub, map_mul, w869122, hsx, w660186, w733392.P, w733392.p, hn, w733392.v150566]
    simp only [map_neg, map_add, map_one]
    ring
  · show α (((-(1 + w053395 O x1 w223984 hx hy)) ^ 2 - 3 * (w053395 O x1 w223984 hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        w095404 O x1 w223984 hx hy (w265440 O x1 w223984 hx hy i).1)) * Ring.inverse (9 * (N : w617383 O x1 w223984 hx hy) ^ 2)) =
        w733392.Q (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_mul, w536666, map_sub, map_mul, map_sub, map_mul, w038255, w733392.Q, hn, w733392.v150566]
    simp only [map_neg, map_add, map_one, map_pow, map_ofNat]
    ring
  · show α ((2 * (-(1 + w053395 O x1 w223984 hx hy)) ^ 3 * Ring.inverse 27 - (-(1 + w053395 O x1 w223984 hx hy)) * (w053395 O x1 w223984 hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        w095404 O x1 w223984 hx hy (w265440 O x1 w223984 hx hy i).1) * Ring.inverse 3 +
        (-4 * (-(1 + w053395 O x1 w223984 hx hy)) * ∑ i ∈ Finset.Ioo 0 N, w095404 O x1 w223984 hx hy (w265440 O x1 w223984 hx hy i).1 -
          7 * ∑ i ∈ Finset.Ioo 0 N, (2 * (w971688 (w053395 O x1 w223984 hx hy)).eval (w265440 O x1 w223984 hx hy i).1 +
            (w265440 O x1 w223984 hx hy i).1 * w095404 O x1 w223984 hx hy (w265440 O x1 w223984 hx hy i).1))) *
        Ring.inverse (2 * (N : w617383 O x1 w223984 hx hy) ^ 3)) = w733392.R (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, map_one, w833355, w869122, w264240, w038255, w342257]
    rw [w733392.R, hn, w733392.v150566]
    ring

theorem w402359 {E : Type} [Field E] [DecidableEq E] (α : w617383 O x1 w223984 hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (w557215 : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (w651222 (α (w053395 O x1 w223984 hx hy))).toAffine.Nonsingular (α (v395442 O x1 w223984 hx hy))
          (α (w989778 O x1 w223984 hx hy)))
        (hi : (w651222 (α (w053395 O x1 w223984 hx hy))).toAffine.Nonsingular (α (w265440 O x1 w223984 hx hy i).1)
          (α (w265440 O x1 w223984 hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : w617383 O x1 w223984 hx hy)) (hu2 : IsUnit (2 : w617383 O x1 w223984 hx hy))
    (w506213 : IsUnit (N : w617383 O x1 w223984 hx hy))
    (hul : IsUnit (2 * w053395 O x1 w223984 hx hy * (w053395 O x1 w223984 hx hy - 1)))
    (l' x' y' : E) (hl : α (w053395 O x1 w223984 hx hy) = l') (hxx : α (v395442 O x1 w223984 hx hy) = x')
    (w315725 : α (w989778 O x1 w223984 hx hy) = y') (h' : (w651222 l').toAffine.Nonsingular x' y')
    (w472461 : addOrderOf (Point.some _ _ h') = N) (i : Fin 5) :
    α (w380183 O x1 w223984 hx hy N i) = w219778 l' (AddSubgroup.zmultiples (Point.some _ _ h')) i := by
  subst hl hxx w315725
  exact w917672 O x1 w223984 hx hy α N hN w557215 hu3 hu2 w506213 hul h' w472461 i

end w023392

end

end w733392.L.w939131

namespace w733392.L.w939131

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem v259204 {A E : Type} [CommRing A] [CommRing E] (α : A →+* E) (v : Fin 5 → A)
    (g : MvPolynomial (Fin 5) ℤ) : α (MvPolynomial.aeval v g) = MvPolynomial.aeval (fun i => α (v i)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]

theorem w223426 : Subring.closure (Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ)) = ⊤ := by
  have w264725 : ∀ g : MvPolynomial (Fin 5) ℤ, g ∈ Subring.closure (Set.range MvPolynomial.X) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [show MvPolynomial.C a = ((a : ℤ) : MvPolynomial (Fin 5) ℤ) by simp]
      exact intCast_mem _ a
    | add p q hp hq => exact Subring.add_mem _ hp hq
    | mul_X p i hp => exact Subring.mul_mem _ hp (Subring.subset_closure ⟨i, rfl⟩)
  exact eq_top_iff.2 fun g _ => w264725 g

theorem w540984 {E : Type} [CommRing E] (δ : E → E) (w081924 : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a) : ∃ δ' : Derivation ℤ E E, ∀ a, δ' a = δ a := by
  let f : E →+ E := AddMonoidHom.mk' δ w081924
  have h1 : δ 1 = 0 := by
    have := hmul 1 1; simp only [one_mul, mul_one] at this
    linear_combination -this
  refine ⟨Derivation.mk' ⟨⟨δ, w081924⟩, fun n a => ?_⟩ (fun a b => ?_), fun a => rfl⟩
  · exact map_zsmul f n a
  · simp only [smul_eq_mul]; exact hmul a b

section Main

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 w223984 : L) (hx : x1 ∈ O) (hy : w223984 ∈ O)

theorem w775518 : ∃ d : Derivation ℤ (w617383 O x1 w223984 hx hy) (w617383 O x1 w223984 hx hy), w754644 (O := O) d ∧
    d (v395442 O x1 w223984 hx hy) = 0 ∧ d (w989778 O x1 w223984 hx hy) = 1 := by
  haveI := w736456 O x1 w223984 hx hy
  obtain ⟨D', hD', -⟩ := w733392.G.w850572 O (MvPolynomial (Fin 2) O) (w617383 O x1 w223984 hx hy)
    (w485854 O x1 w223984 hx hy).primeCompl (MvPolynomial.pderiv 1)
  refine ⟨D'.restrictScalars ℤ, fun c => ?_, ?_, ?_⟩
  · rw [Derivation.restrictScalars_apply]; exact D'.map_algebraMap c
  · rw [Derivation.restrictScalars_apply, v395442, hD', MvPolynomial.pderiv_X]; simp
  · rw [Derivation.restrictScalars_apply, w989778, hD', MvPolynomial.pderiv_X]; simp

theorem w761540 (N : ℕ) (d : Derivation ℤ (w617383 O x1 w223984 hx hy) (w617383 O x1 w223984 hx hy)) (w924089 : w754644 (O := O) d)
    (hdl : d (w053395 O x1 w223984 hx hy) = 0) (w954294 : IsUnit (d (w147219 O x1 w223984 hx hy N)))
    (hw : IsUnit (v395442 O x1 w223984 hx hy * (v395442 O x1 w223984 hx hy - 1))) (w869344 : IsUnit (2 * w989778 O x1 w223984 hx hy)) :
    ∃ w231127 : Derivation ℤ (w617383 O x1 w223984 hx hy) (w617383 O x1 w223984 hx hy), w754644 (O := O) w231127 ∧
      w231127 (w053395 O x1 w223984 hx hy) = 1 ∧ w231127 (w147219 O x1 w223984 hx hy N) = 0 := by
  obtain ⟨e, w578394, hex, w681325⟩ := w775518 O x1 w223984 hx hy
  have w865760 : e (v395442 O x1 w223984 hx hy * (v395442 O x1 w223984 hx hy - 1)) = 0 := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hex]; simp
  have w298783 : e (w053395 O x1 w223984 hx hy) =
      -(2 * w989778 O x1 w223984 hx hy * Ring.inverse (v395442 O x1 w223984 hx hy * (v395442 O x1 w223984 hx hy - 1))) := by
    rw [w053395, map_sub, hex, Derivation.leibniz, w880910 e _ hw, w865760, Derivation.leibniz_pow, w681325]
    simp only [smul_eq_mul, mul_zero, zero_add, zero_sub, mul_one]
    ring
  have hu : IsUnit (e (w053395 O x1 w223984 hx hy)) := by
    rw [w298783]; exact (w869344.mul (w619484 _ hw)).neg
  have w390563 : (Ring.inverse (e (w053395 O x1 w223984 hx hy)) • e) (w053395 O x1 w223984 hx hy) = 1 := by
    rw [Derivation.smul_apply, smul_eq_mul, Ring.inverse_mul_cancel _ hu]
  refine ⟨Ring.inverse (e (w053395 O x1 w223984 hx hy)) • e -
    ((Ring.inverse (e (w053395 O x1 w223984 hx hy)) • e) (w147219 O x1 w223984 hx hy N) * Ring.inverse (d (w147219 O x1 w223984 hx hy N))) • d,
    fun c => ?_, ?_, ?_⟩
  · rw [Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply, w578394 c, w924089 c]; simp
  · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, hdl, mul_zero, sub_zero]
    exact Ring.inverse_mul_cancel _ hu
  · rw [Derivation.sub_apply, Derivation.smul_apply (r := _ * _), smul_eq_mul, mul_assoc,
      Ring.inverse_mul_cancel _ w954294, mul_one, sub_self]

end Main

theorem w267830 (w637049 : w633438) (w856353 : w864513) : w000853 := by
  classical
  intro L _ _ _ w702372 x1 w223984 h N O h5 w472461 hU hx hy
  obtain ⟨hx', hy', -, -, w869344, -, hw, w308160, w557215⟩ := w637049 L w702372 x1 w223984 h N O h5 w472461 hU
  obtain ⟨d, w924089, -, -, hdl, -, w767044, -, w727391⟩ := w856353 L w702372 x1 w223984 h N O h5 w472461 hU hx hy
  have hdu : IsUnit (d (w147219 O x1 w223984 hx hy N)) := w212565 O x1 w223984 hx hy _ w727391
  refine ⟨w761540 O x1 w223984 hx hy N d w924089 hdl hdu hw w869344, ?_⟩
  intro w231127 w886360 w785565 w706330 Φ
  have w083233 : ∀ k : ℕ, O.valuation (k : L) = 1 → IsUnit (k : O) := fun k hk =>
    (O.valuation_eq_one_iff _).2 (by simpa using hk)
  have w485807 : ∀ k : ℕ, IsUnit (k : O) → IsUnit (k : w617383 O x1 w223984 hx hy) := fun k hk => by
    have := hk.map (algebraMap O (w617383 O x1 w223984 hx hy)); rwa [map_natCast] at this
  have w951229 : IsUnit ((2 * N : ℕ) : O) := w083233 _ (by push_cast; exact hU.1)
  have w939245 : IsUnit ((2 : ℕ) : O) := by
    rw [Nat.cast_mul] at w951229; exact isUnit_of_mul_isUnit_left w951229
  have w204567 : IsUnit (2 * (N : w617383 O x1 w223984 hx hy)) := by
    have := w485807 _ w951229; push_cast at this; exact this
  have hu2 : IsUnit (2 : w617383 O x1 w223984 hx hy) := isUnit_of_mul_isUnit_left w204567
  have w506213 : IsUnit (N : w617383 O x1 w223984 hx hy) := isUnit_of_mul_isUnit_right w204567
  have hu3 : IsUnit (3 : w617383 O x1 w223984 hx hy) := by
    have := w485807 3 (w083233 3 (by rw [Nat.cast_ofNat]; exact hU.2.1)); rwa [Nat.cast_ofNat] at this
  have hul : IsUnit (2 * w053395 O x1 w223984 hx hy * (w053395 O x1 w223984 hx hy - 1)) := by
    apply w212565
    have ha : IsUnit (w804643 O x1 w223984 hx hy (w053395 O x1 w223984 hx hy)) :=
      (O.valuation_eq_one_iff _).2 (by rw [w308160]; exact hU.2.2.1)
    have w350689 : IsUnit (w804643 O x1 w223984 hx hy (w053395 O x1 w223984 hx hy) - 1) :=
      (O.valuation_eq_one_iff _).2 (by push_cast; rw [w308160, Valuation.map_sub_swap]; exact hU.2.2.2)
    rw [show (2 : w617383 O x1 w223984 hx hy) = ((2 : ℕ) : w617383 O x1 w223984 hx hy) by norm_num, map_mul, map_mul, map_sub,
      map_natCast, map_one]
    exact (w939245.mul ha).mul w350689
  let α0 : w617383 O x1 w223984 hx hy →+* L := (algebraMap O L).comp (w804643 O x1 w223984 hx hy)
  let S : w617383 O x1 w223984 hx hy →+* PowerSeries L := w372889 w231127 α0
  let α : w617383 O x1 w223984 hx hy →+* LaurentSeries L := (HahnSeries.ofPowerSeries ℤ L).comp S
  have hS : ∀ b, S b = Φ b := fun b => rfl
  have w261218 : Φ (w147219 O x1 w223984 hx hy N) = 0 := by
    ext j
    show (PowerSeries.coeff j) (w733392.G.w015023 w231127 α0 (w147219 O x1 w223984 hx hy N)) = 0
    rw [w733392.G.w015023, PowerSeries.coeff_mk]
    cases j with
    | zero =>
      show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (w804643 O x1 w223984 hx hy (w147219 O x1 w223984 hx hy N)) = 0
      rw [w767044, map_zero, smul_zero]
    | succ k =>
      rw [Function.iterate_succ_apply, w706330, Function.iterate_fixed (map_zero w231127), map_zero, smul_zero]
  have w326389 : Φ (w053395 O x1 w223984 hx hy) = PowerSeries.C w702372 + PowerSeries.X := by
    ext j
    show (PowerSeries.coeff j) (w733392.G.w015023 w231127 α0 (w053395 O x1 w223984 hx hy)) = _
    rw [w733392.G.w015023, PowerSeries.coeff_mk]
    rcases j with _ | _ | j
    · show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (w804643 O x1 w223984 hx hy (w053395 O x1 w223984 hx hy)) = _
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, map_add, PowerSeries.coeff_C,
        PowerSeries.coeff_X, if_true]
      rw [show algebraMap O L (w804643 O x1 w223984 hx hy (w053395 O x1 w223984 hx hy)) = w702372 from w308160]
      simp
    · rw [Function.iterate_one, w785565, map_one]
      simp [PowerSeries.coeff_X]
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, w785565, Derivation.map_one_eq_zero,
        Function.iterate_fixed (map_zero w231127), map_zero, smul_zero]
      simp [PowerSeries.coeff_X]
  have w307382 := w557215 (LaurentSeries L) α
  obtain ⟨hT, -, -⟩ := w307382 1 (by omega) (by omega)
  have w637803 : α (w147219 O x1 w223984 hx hy N) = 0 := by
    show HahnSeries.ofPowerSeries ℤ L (S (w147219 O x1 w223984 hx hy N)) = 0
    rw [hS, w261218, map_zero]
  have w254376 : α (w265440 O x1 w223984 hx hy (N - 1)).1 = α (v395442 O x1 w223984 hx hy) := by
    have := w637803; rw [w147219, map_sub, sub_eq_zero] at this; exact this
  obtain ⟨w984677, hia, w284325⟩ := w307382 (N - 1) (by omega) (by omega)
  have w960564 : (N - 1) • Point.some _ _ hT = Point.some _ _ hia := w284325.symm
  obtain ⟨h1b, hib, w758808⟩ := w307382 (N - 2) (by omega) (by omega)
  have w636199 : (N - 2) • Point.some _ _ hT = Point.some _ _ hib := w758808.symm
  have hsplit : N • Point.some _ _ hT = (N - 1) • Point.some _ _ hT + Point.some _ _ hT := by
    rw [← succ_nsmul]; congr 1; omega
  have w003307 : N • Point.some _ _ hT = 0 := by
    rcases Y_eq_of_X_eq hia.1 hT.1 w254376 with w754174 | w754174
    · exfalso
      have e1 : (N - 1) • Point.some _ _ hT = Point.some _ _ hT := by
        rw [w960564]; simp only [Point.some.injEq]; exact ⟨w254376, w754174⟩
      have e2 : (N - 1) • Point.some _ _ hT = (N - 2) • Point.some _ _ hT + Point.some _ _ hT := by
        rw [← succ_nsmul]; congr 1; omega
      rw [e2, add_eq_right, w636199] at e1
      exact Point.some_ne_zero _ e1
    · have e1 : (N - 1) • Point.some _ _ hT = -Point.some _ _ hT := by
        rw [w960564, Point.neg_some]; simp only [Point.some.injEq]; exact ⟨w254376, w754174⟩
      rw [hsplit, e1, neg_add_cancel]
  have w622704 : addOrderOf (Point.some _ _ hT) = N := by
    rw [addOrderOf_eq_iff (by omega)]
    refine ⟨w003307, fun m hm hm0 => ?_⟩
    obtain ⟨w400513, hi, he⟩ := w307382 m hm0 hm
    have w681963 : m • Point.some _ _ hT = Point.some _ _ hi := he.symm
    rw [w681963]; exact Point.some_ne_zero _
  have w764649 : ∀ i, α (w380183 O x1 w223984 hx hy N i) =
      w219778 (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) i :=
    w917672 O x1 w223984 hx hy α N (by omega) w307382 hu3 hu2 w506213 hul hT w622704
  have w666561 : ∀ i, α0 (w380183 O x1 w223984 hx hy N i) = w219778 w702372 (AddSubgroup.zmultiples (Point.some _ _ h)) i :=
    w402359 O x1 w223984 hx hy α0 N (by omega) (w557215 L α0) hu3 hu2 w506213 hul w702372 x1 w223984 w308160
      (w421792 O x1 w223984 hx hy) (w929477 O x1 w223984 hx hy) h w472461
  obtain ⟨w109557, hD0⟩ := w540984 (E := PowerSeries L) (PowerSeries.derivative (R := L))
    (map_add _) (fun a b => by have h := (PowerSeries.derivative (R := L)).leibniz a b; simp only [smul_eq_mul] at h; exact h)
  obtain ⟨δ, hδ, -⟩ := @w733392.G.w850572 ℤ (PowerSeries L) (LaurentSeries L) _ _ _ (Ring.toIntAlgebra _) (Ring.toIntAlgebra _) _
    (by
      refine ⟨fun n a b => ?_⟩
      simp only [Algebra.smul_def]
      rw [map_zsmul, smul_mul_assoc])
    (Submonoid.powers PowerSeries.X) _ w109557
  have w472162 : ∀ a : PowerSeries L, δ (HahnSeries.ofPowerSeries ℤ L a) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.derivative (R := L) a) := by
    intro a; rw [← hD0]; exact hδ a
  have w627052 := w472162
  have w533637 : ∀ b, α (w231127 b) = δ (α b) := by
    intro b
    show HahnSeries.ofPowerSeries ℤ L (w733392.G.w015023 w231127 α0 (w231127 b)) =
      δ (HahnSeries.ofPowerSeries ℤ L (w733392.G.w015023 w231127 α0 b))
    rw [w627052, (w733392.G.w729725 _ L w231127 α0).2 b]
  have w237843 : α (w053395 O x1 w223984 hx hy) = HahnSeries.ofPowerSeries ℤ L (PowerSeries.C w702372 + PowerSeries.X) := by
    show HahnSeries.ofPowerSeries ℤ L (S (w053395 O x1 w223984 hx hy)) = _
    rw [hS, w326389]
  have w713276 : ∀ c : L, α (w053395 O x1 w223984 hx hy) ≠ HahnSeries.ofPowerSeries ℤ L (PowerSeries.C c) := by
    intro c hc
    rw [w237843] at hc
    have := congrArg (PowerSeries.coeff 1) (HahnSeries.ofPowerSeries_injective hc)
    simp [PowerSeries.coeff_X] at this
  have w664651 : α (w053395 O x1 w223984 hx hy) ≠ 0 := by simpa using w713276 0
  have w302191 : α (w053395 O x1 w223984 hx hy) ≠ 1 := by simpa using w713276 1
  have w982584 : δ (α (w053395 O x1 w223984 hx hy)) = 1 := by
    rw [w237843, w627052, map_add, PowerSeries.derivative_C, PowerSeries.derivative_X, zero_add, map_one]
  haveI : CharZero (LaurentSeries L) :=
    charZero_of_injective_algebraMap (algebraMap L (LaurentSeries L)).injective
  haveI : Finite (AddSubgroup.zmultiples (Point.some _ _ hT)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, w622704]; omega)
  have hV3 := w733392.V.w721931 (LaurentSeries L) (α (w053395 O x1 w223984 hx hy)) w664651 w302191
    (AddSubgroup.zmultiples (Point.some _ _ hT)) δ w982584
  let Ψ : MvPolynomial (Fin 5) ℤ →+* PowerSeries L :=
    S.comp (MvPolynomial.aeval (R := ℤ) (w380183 O x1 w223984 hx hy N)).toRingHom
  have hΨ : ∀ g, Ψ g = S (MvPolynomial.aeval (w380183 O x1 w223984 hx hy N) g) := fun g => rfl
  have hgen : ∀ g ∈ Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ),
      PowerSeries.derivative (R := L) (Ψ g) = Ψ (D ℤ g) := by
    rintro _ ⟨i, rfl⟩
    rw [hΨ, hΨ, MvPolynomial.aeval_X]
    show PowerSeries.derivative (R := L) (w733392.G.w015023 w231127 α0 (w380183 O x1 w223984 hx hy N i)) = _
    rw [(w733392.G.w729725 _ L w231127 α0).2]
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    show α (w231127 (w380183 O x1 w223984 hx hy N i)) = α (MvPolynomial.aeval (w380183 O x1 w223984 hx hy N) (D ℤ (MvPolynomial.X i)))
    have hf2 : (fun k => α (w380183 O x1 w223984 hx hy N k)) =
        w219778 (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) := funext w764649
    rw [w533637, w764649, hV3 i, v259204, hf2]
  refine ⟨w261218, w326389, hT, w622704, fun i => w764649 i, fun i => ?_⟩
  have key := w733392.G.w716244 (MvPolynomial (Fin 5) ℤ) L (D ℤ) _ w223426 Ψ hgen (MvPolynomial.X i)
  have w563723 : Ψ (MvPolynomial.X i) = Φ (w380183 O x1 w223984 hx hy N i) := by
    rw [hΨ, MvPolynomial.aeval_X]; rfl
  rw [← w563723, key]
  unfold w733392.G.w015023
  congr 1
  funext j
  congr 1
  rw [RingHom.comp_apply, hΨ]
  show PowerSeries.constantCoeff (w733392.G.w015023 w231127 α0 _) = _
  rw [w733392.G.w015023, PowerSeries.constantCoeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Function.iterate_zero, id, v259204]
  have hf : (fun k => α0 (w380183 O x1 w223984 hx hy N k)) = w219778 w702372 (AddSubgroup.zmultiples (Point.some _ _ h)) :=
    funext w666561
  exact congrArg (fun v => MvPolynomial.aeval v ((⇑(D ℤ))^[j] (MvPolynomial.X i))) hf

end

end w733392.L.w939131

namespace w733392.L

theorem w564601 : w000853 := w939131.w267830 w589714 w030136

end w733392.L
