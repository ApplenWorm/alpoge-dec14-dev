module
public import P.M71264

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {K : Type} [Field K] {W : WeierstrassCurve K}

def w612997 : W.toAffine.Point → K
  | 0 => 0
  | .some x _ _ => x

def w202729 : W.toAffine.Point → K
  | 0 => 0
  | .some _ y _ => y

noncomputable def w503540 (W : WeierstrassCurve K) (x₀ y₀ : K) : K[X] :=
  2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) +
    C (y₀ ^ 2 + (y₀ + W.a₁ * x₀ + W.a₃) ^ 2) + C W.a₁ * (X - C x₀) * C (W.a₁ * x₀ + W.a₃) -
    2 * (C W.a₂ + X + C x₀) * (X - C x₀) ^ 2

noncomputable def w787782 (S : Finset W.toAffine.Point) : K[X] :=
  ∏ T ∈ S, (X - C (w612997 T)) ^ 2

open Classical in
noncomputable def w488802 (S : Finset W.toAffine.Point) : K[X] :=
  ∑ T ∈ S, w503540 W (w612997 T) (w202729 T) * ∏ T' ∈ S.erase T, (X - C (w612997 T')) ^ 2

open Classical in
private theorem w218611 {u v x₀ y₀ : K} (h : W.toAffine.Nonsingular u v)
    (hT : W.toAffine.Nonsingular x₀ y₀) (hx : u ≠ x₀) :
    (w612997 (.some u v h + .some x₀ y₀ hT) + w612997 (.some u v h + -.some x₀ y₀ hT)) *
      (u - x₀) ^ 2 = (w503540 W x₀ y₀).eval u := by
  have w713276 : u - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have heq := (W.toAffine.equation_iff u v).mp h.1
  rw [Point.neg_some, Point.add_of_X_ne hx, Point.add_of_X_ne hx]
  simp only [w612997, addX, slope_of_X_ne hx, negY, w503540, eval_add, eval_sub, eval_mul,
    eval_pow, eval_X, eval_C, eval_ofNat]
  field_simp
  linear_combination 2 * heq

theorem w918894 (S : Finset W.toAffine.Point) {u : K} (hu : ∀ T ∈ S, u ≠ w612997 T) :
    (w787782 S).eval u ≠ 0 := by
  simp only [w787782, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun T hT ↦ pow_ne_zero _ (sub_ne_zero.mpr (hu T hT))

open Classical in
theorem w401901 (S : Finset W.toAffine.Point)
    (h0 : (0 : W.toAffine.Point) ∉ S) (hneg : ∀ T ∈ S, -T ∈ S) {u v : K}
    (h : W.toAffine.Nonsingular u v) (hu : ∀ T ∈ S, u ≠ w612997 T) :
    2 * (∑ T ∈ S, w612997 (.some u v h + T)) * (w787782 S).eval u = (w488802 S).eval u := by
  have hsym : ∑ T ∈ S, w612997 (.some u v h + -T) = ∑ T ∈ S, w612997 (.some u v h + T) :=
    Finset.sum_nbij' (fun T ↦ -T) (fun T ↦ -T) hneg hneg (fun T _ ↦ neg_neg T)
      (fun T _ ↦ neg_neg T) (fun _ _ ↦ rfl)
  have w286148 : ∀ T ∈ S, (w612997 (.some u v h + -T) + w612997 (.some u v h + T)) *
      (u - w612997 T) ^ 2 = (w503540 W (w612997 T) (w202729 T)).eval u := by
    intro T hT
    rcases T with _ | ⟨x₀, y₀, hT'⟩
    · exact absurd hT h0
    · rw [add_comm]
      exact w218611 h hT' (hu _ hT)
  rw [two_mul, ← congrArg (· + _) hsym, ← Finset.sum_add_distrib]
  simp only [w787782, w488802, eval_prod, eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_X,
    eval_C, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [← Finset.mul_prod_erase S (fun T' ↦ (u - w612997 T') ^ 2) hT, ← mul_assoc, w286148 T hT]

variable {K' : Type} [Field K'] (f : K →+* K') {W' : WeierstrassCurve K'}

open Classical in
theorem w746981 (m : W.toAffine.Point → W'.toAffine.Point) (hm : Function.Injective m)
    (hx : ∀ T, w612997 (m T) = f (w612997 T)) (S : Finset W.toAffine.Point) :
    w787782 (S.image m) = (w787782 S).map f := by
  simp only [w787782, Finset.prod_image hm.injOn, hx, Polynomial.map_prod, Polynomial.map_pow,
    Polynomial.map_sub, map_X, map_C]

open Classical in
theorem w097048 (hW : W.map f = W') (m : W.toAffine.Point → W'.toAffine.Point)
    (hm : Function.Injective m) (hx : ∀ T, w612997 (m T) = f (w612997 T))
    (hy : ∀ T, w202729 (m T) = f (w202729 T)) (S : Finset W.toAffine.Point) :
    w488802 (S.image m) = (w488802 S).map f := by
  subst hW
  simp only [w488802, Finset.sum_image hm.injOn, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [← Finset.image_erase hm, Finset.prod_image fun _ _ _ _ hab ↦ hm hab]
  simp only [hx, hy, w503540, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, Polynomial.map_ofNat,
    map_add, map_mul, map_pow]

end w387988
