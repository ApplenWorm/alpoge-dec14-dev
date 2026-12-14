import P.M12331
import P.M47328

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace w129986

theorem w631476 {K : Type} [Field K] {de : ℕ} (f : w247009 K de) (x : Option K) (n : ℕ) :
    ∃ c : K, c ≠ 0 ∧ f.v089970^[n] (w752720 x) = c • w752720 ((w373349 f)^[n] x) := by
  obtain ⟨-, -, -, -, -, -, -, ne, w942729⟩ := M.w776136 K de f
  induction n with
  | zero => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, hc, e⟩ := ih
    obtain ⟨a, ha, e'⟩ := w300491.w317189 (ne _ (w300491.w937067 ((w373349 f)^[n] x)))
    refine ⟨c ^ de * a⁻¹, mul_ne_zero (pow_ne_zero _ hc) (inv_ne_zero ha), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, w942729, w373349.eq_1 f ((w373349 f)^[n] x), e', smul_smul,
      inv_mul_cancel_right₀ ha]

theorem w334565 {K : Type} [Field K] {de : ℕ} (f : w247009 K de) (x : Option K) {m n : ℕ} (h : m ≠ n)
    (e : (w373349 f)^[m] x = (w373349 f)^[n] x) : w561505 f x := by
  wlog hmn : m < n generalizing m n
  · exact this h.symm e.symm (by omega)
  obtain ⟨a, ha, e₁⟩ := w631476 f x m
  obtain ⟨b, hb, e₂⟩ := w631476 f x n
  exact ⟨m, n, hmn, b * a⁻¹, mul_ne_zero hb (inv_ne_zero ha), by rw [e₁, e₂, e, smul_smul, inv_mul_cancel_right₀ ha]⟩

theorem v551462 (de : ℕ) : w931068 de := by
  intro hde w641148
  obtain ⟨c, hc, h⟩ := w920414 de hde w641148
  have t := w913308
  have w491136 := t.w894543 t.m0 (t.w066881 w137436.w905775 t.m0)
  obtain ⟨C, -, w894543⟩ := w491136 de hde
  refine ⟨2 * c, fun K _ _ f x hx => ?_⟩
  have s0 : 0 ≤ size f := (Nat.cast_nonneg _).trans (t.w493812 w491136 (t.w258653 t.m0 w491136) de hde K f ∅).1
  have h := h K f
  rw [← Nat.cast_pow, ← Nat.cast_mul] at h
  have w314287 : 0 < c * finrank ℚ K ^ 1080 := Nat.mul_pos hc (pow_pos finrank_pos _)
  rw [mul_assoc]
  generalize c * finrank ℚ K ^ 1080 = N at h w314287 ⊢
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  have ht : ∀ n, w633609 f ((w373349 f)^[n] x) = (de : ℝ) ^ n * w633609 f x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', w484841, w373349.eq_1 f ((w373349 f)^[n] x),
        (w894543 K f _ ((t.m0 K de f).2.2.2.2.2.2.2.1 _ (w300491.w937067 _))).2.2.2.2.2, (w894543 K f _ (w300491.w937067 _)).2.2.2.1,
        ← w484841, ih, pow_succ', mul_assoc]
  by_contra hn
  have := h ((range (N + 1)).image fun n => (w373349 f)^[n] x) fun y hy => by
    obtain ⟨n, hn', rfl⟩ := mem_image.1 hy
    have p : (0 : ℝ) < (de : ℝ) ^ N := by positivity
    rw [ht]
    calc _ ≤ (de : ℝ) ^ N * (size f / de ^ (2 * N)) := mul_le_mul (pow_le_pow_right₀ D1 (Nat.lt_succ_iff.1
          (mem_range.1 hn'))) (not_le.1 hn).le (w894543 K f _ (w300491.w937067 x)).2.1 p.le
      _ = size f / de ^ N := by rw [two_mul, pow_add, ← mul_div_assoc, mul_div_mul_left _ _ p.ne']
      _ ≤ _ := div_le_div_of_nonneg_left s0 (Nat.cast_pos.2 w314287)
          (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < de)).le)
  rw [card_image_of_injective _ fun m n e => by_contra fun hmn => hx (w334565 f x hmn e), card_range,
    Nat.cast_le] at this
  omega

open MvPolynomial in
def w806642 {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] : w247009 K 4 where
  F := M.v489398 4 ![-W.b₈, -2 * W.b₆, -W.b₄, 0, 1]
  G := M.v489398 4 ![W.b₆, 2 * W.b₄, W.b₂, 4, 0]
  w408736 := M.w507728 _ _
  w139859 := M.w507728 _ _
  w458269 v w573381 := by
    by_contra hn
    push Not at hn
    rw [M.w077712, M.w077712] at hn
    refine (W.map (algebraMap K (AlgebraicClosure K))).addSubMap_ne_zero (x := ![v 0 ^ 2, 2 * v 0 * v 1, v 1 ^ 2])
      (fun h => w573381 (funext fun i => ?_)) (funext fun i => ?_)
    · fin_cases i
      · exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h 0)
      · exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h 2)
    · obtain ⟨h₁, h₂⟩ := hn
      simp [Fin.sum_univ_five, map_ofNat] at h₁ h₂
      fin_cases i <;> simp [WeierstrassCurve.addSubMap]
      · linear_combination h₁
      · linear_combination h₂
      · ring

theorem w581206 {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] (x z : K) : (w806642 W).v089970 ![x, z] =
    ![x ^ 4 - W.b₄ * x ^ 2 * z ^ 2 - 2 * W.b₆ * x * z ^ 3 - W.b₈ * z ^ 4,
      4 * x ^ 3 * z + W.b₂ * x ^ 2 * z ^ 2 + 2 * W.b₄ * x * z ^ 3 + W.b₆ * z ^ 4] := by
  rw [w247009.v089970, w806642]
  simp only [M.w004672]
  congr 1
  · simp [Fin.sum_univ_five]; ring
  · congr 1; simp [Fin.sum_univ_five]; ring

open WeierstrassCurve.Affine in
theorem w283336 {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) :
    w373349 (w806642 W) (w231031 P.xRep) = w231031 (P + P).xRep := by
  cases P with
  | zero =>
    change w373349 (w806642 W) (w231031 (w752720 none)) = w231031 ((0 : W.toAffine.Point) + 0).xRep
    rw [w300491.w115115, add_zero, w373349, w752720, w581206, Point.xRep_zero]
    simp [w231031]
  | some x y h =>
    have e := (equation_iff x y).1 h.1
    have g : 4 * x ^ 3 * 1 + W.b₂ * x ^ 2 * 1 ^ 2 + 2 * W.b₄ * x * 1 ^ 3 + W.b₆ * 1 ^ 4 =
        (y - W.toAffine.negY x y) ^ 2 := by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
      linear_combination -4 * e
    rw [Point.xRep_some, show ![x, 1] = w752720 (some x) from rfl, w300491.w115115, w373349, w752720, w581206, g]
    by_cases hy : y = W.toAffine.negY x y
    · rw [Point.add_self_of_Y_eq hy, Point.xRep_zero, ← hy]
      simp [w231031]
    · have hy' := sub_ne_zero.2 hy
      rw [Point.add_self_of_Y_ne hy, Point.xRep_some, slope_of_Y_ne rfl hy]
      simp only [w231031, Matrix.cons_val_one, Matrix.cons_val_zero, pow_ne_zero 2 hy', one_ne_zero, if_false, div_one,
        Option.some.injEq, addX]
      field_simp
      simp only [WeierstrassCurve.b₈, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
      linear_combination (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * e

theorem v422919 : w195000 := by
  intro w641148
  obtain ⟨c, -, h⟩ := w599685 4 (by norm_num) w641148
  refine ⟨2 * c, fun K _ _ _ W _ T hT => ?_⟩
  have it : ∀ (P : W.toAffine.Point) n, (w373349 (w806642 W))^[n] (w231031 P.xRep) = w231031 (2 ^ n • P).xRep := fun P n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, w283336, pow_succ', mul_smul, two_smul]
  have a := h K (w806642 W) (T.image fun P => w231031 P.xRep) fun x hx => by
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hx
    obtain ⟨m, -, n, -, hmn, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := fun n : ℕ => 2 ^ n • P)
      (t := (AddSubmonoid.multiples P : Set W.toAffine.Point)) (fun n _ => ⟨2 ^ n, rfl⟩) (hT P hP).finite_multiples
    exact w334565 _ _ hmn (by rw [it, it, e])
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le] at a
  have back : ∀ P : W.toAffine.Point, w752720 (w231031 P.xRep) = P.xRep := fun P => by
    cases P with
    | zero => exact congrArg w752720 (w300491.w115115 none)
    | some x y h => exact congrArg w752720 (w300491.w115115 (some x))
  have b := card_le_mul_card_image (f := fun P : W.toAffine.Point => w231031 P.xRep) T 2 fun x hx => by
    obtain ⟨P, -, rfl⟩ := mem_image.1 hx
    refine (card_le_card (t := {P, -P}) fun Q hQ => ?_).trans card_le_two
    have := congrArg w752720 (mem_filter.1 hQ).2
    rw [back, back] at this
    simpa using WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep this
  rw [mul_assoc]
  exact b.trans (Nat.mul_le_mul_left _ a)

end w129986

end w018216.v568754

theorem w018216.w461791 : w018216.w195000 := w018216.v568754.w129986.v422919

theorem w018216.w793497 (de : ℕ) : w018216.w931068 de := w018216.v568754.w129986.v551462 de
