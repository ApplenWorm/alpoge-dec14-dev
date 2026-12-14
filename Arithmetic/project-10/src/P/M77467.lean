module
public import P.M83014

@[expose] public section

namespace w387988

open Filter Topology

noncomputable def w746151 {W : WeierstrassCurve ℚ} (P : W.toAffine.Point) : ℝ :=
  limUnder atTop fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m

def w322757 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    ∀ P : (W.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
      c * Real.log |(W.Δ : ℝ)| ≤ w746151 P

def w372911 : Prop := w672218 → w322757

def w598862 : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ),
    ∃ e : W.toAffine.Point ≃+ (C • W).toAffine.Point, ∃ a b : ℚ, a ≠ 0 ∧
      ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
        (h' : (C • W).toAffine.Nonsingular (a * x + b) y'),
        e (.some x y h) = .some (a * x + b) y' h'

def w186132 : Prop :=
  ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    ∃ A B : ℤ, w160820 A B ≠ 0 ∧ w102580 A B ∧
      Real.log |(W.Δ : ℝ)| ≤ Real.log |(w160820 A B : ℝ)| + C ∧
      ∃ e : (W.baseChange ℚ).toAffine.Point ≃+ w131508 A B, ∃ a b : ℚ, a ≠ 0 ∧
        ∀ (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y), ∃ (y' : ℚ)
          (h' : (w923474 A B).toAffine.Nonsingular (a * x + b) y'),
          e (.some x y h) = .some (a * x + b) y' h'

def w060553 : Prop := w880273 → w598862 → w186132

def w308018 : Prop :=
  ∀ a b : ℚ, a ≠ 0 → ∃ C : ℝ, ∀ x : ℚ, |Height.logHeight₁ (a * x + b) - Height.logHeight₁ x| ≤ C

def w083544 : Prop :=
  w905640 → w186132 → w730848 → w308018 → w322757

theorem w723911 (hL : w004377) (hS : w060553)
    (hM : w880273) (hV : w598862) (hH : w730848)
    (hA : w308018) (hC : w083544) : w372911 :=
  fun w126156 ↦ hC (hL w126156) (hS hM hV) hH hA

end w387988
