module

public import P.M27720
public import P.M36315
public import P.M08541

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w565168
open w903466
theorem w342624 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] (x y : X) :
    w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have := (abs_le.1 (w248048 x y)).2
  refine (pow_le_pow_iff_left₀ (w603083 _) (by linarith [w603083 x, w603083 y])
    two_ne_zero).1 ?_
  nlinarith [w909958 x y]
theorem w881970 {X : Type*} [MetricSpace X] [w903466 X] (x y : X) : w225675 x ≤ dist x y + w225675 y :=
  dist_triangle x y 0

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {hM : M.v296260 = 1} {L : w326873 M hM}
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R m ε : ℝ} {z : ι → M.F}
  {ξ ζ : w560912 L.S}
abbrev w938749 (L : w326873 M hM) (ν : ι → K) (z : ι → M.F) (ξ : w560912 L.S) : ℝ :=
  w369695 fun i => dist (z i) (L.w649606 (ν i) ξ)
omit [Nonempty ι] in
theorem w138128 (z : ι → M.F) (ξ : w560912 L.S) :
    L.w707904 ν ϑ z ξ = w938749 L ν z ξ ^ 2 / 2 + ϑ * (L.w991640 ξ).toReal := by
  rw [w938749, w003482]; rfl
theorem v485862 (h : L.v210510 ν ϑ z ξ) (w370961 : 0 ≤ ϑ) (hz : ∀ i, w225675 (z i) ≤ m) :
    w938749 L ν z ξ ≤ m ∧ ϑ * (L.w991640 ξ).toReal ≤ m ^ 2 / 2 := by
  have hm := (w603083 _).trans (hz (Classical.arbitrary ι))
  have e := (w138128 z ξ).symm.trans_le h.w094141
  have := (Finset.expect_le_expect (s := .univ) fun i _ =>
    pow_le_pow_left₀ (w603083 _) (hz i) 2).trans_eq (Fintype.expect_const (m ^ 2))
  have := mul_nonneg w370961 (L.w991640 ξ).toReal_nonneg
  exact ⟨(pow_le_pow_iff_left₀ (w555682 _) hm two_ne_zero).1 (by linarith),
    by nlinarith [sq_nonneg (w938749 L ν z ξ)]⟩
theorem w804525 (h : L.v210510 ν ϑ z ξ) (w370961 : 0 ≤ ϑ) (hz : ∀ i, w225675 (z i) ≤ m) : w225675 ξ ≤ m := by
  have e := h.w304582
  have := (Finset.expect_le_expect (s := .univ) fun i _ => (le_abs_self _).trans
    ((w248048 (z i) (L.w649606 (ν i) ξ)).trans ((mul_le_mul_of_nonneg_right (hz i)
      (w603083 _)).trans_eq (by rw [L.w650982])))).trans_eq (Fintype.expect_const (m * w225675 ξ))
  simp only [w326873.w357619] at e
  nlinarith [mul_nonneg w370961 (L.w991640 ξ).toReal_nonneg, w603083 ξ,
    (w603083 _).trans (hz (Classical.arbitrary ι))]
theorem w778932 (hν : v234420 ν π) (hR : 0 ≤ R) (hξ : w032032 ξ R) (hζ : w032032 ζ R)
    (h₁ : L.w991640 ξ ≠ ∞) (h₂ : L.w991640 ζ ≠ ∞) (hε₀ : 0 ≤ ε)
    (hε : 2 * (π * (2 * R * ((L.w991640 ξ).toReal + (L.w991640 ζ).toReal))) ≤ ε ^ 2) :
    w369695 (fun i => dist (L.w649606 (ν i) (ξ ⊞₂ ζ)) (L.w649606 (ν i) ξ ⊞₂ L.w649606 (ν i) ζ)) ≤ ε := by
  refine w261788 hε₀ ((Finset.expect_le_expect fun i _ => L.w202303 (ν i) ξ ζ).trans ?_)
  rw [← Finset.mul_expect]
  linarith [L.w974801 hν hR hξ hζ h₁ h₂]
theorem w979470 (hξ : w032032 ξ R) (hζ : w032032 ζ R) (h₁ : L.w991640 ξ ≠ ∞) (h₂ : L.w991640 ζ ≠ ∞) :
    L.w991640 (ξ ⊞₂ ζ) ≠ ∞ ∧ (L.w991640 (ξ ⊞₂ ζ)).toReal ≤ (L.w991640 ξ).toReal + (L.w991640 ζ).toReal := by
  have top := ENNReal.add_ne_top.2 ⟨h₁, h₂⟩
  exact ⟨ne_top_of_le_ne_top top (L.w493800 hξ hζ),
    (ENNReal.toReal_mono top (L.w493800 hξ hζ)).trans_eq (ENNReal.toReal_add h₁ h₂)⟩
theorem v834982 {x : ι → M.F} {χ w545084 : w560912 L.S} {β : ℝ} (hν : v234420 ν π) (w370961 : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hβ : 0 ≤ β) (hz : ∀ i, w225675 (z i) ≤ m) (hχ : w032032 χ R) (fin : L.w991640 χ ≠ ∞)
    (hx : ∀ i, dist (x i) (L.w649606 (ν i) χ) ≤ β) (h₀ : L.v210510 ν ϑ z w545084) (w315680 : w032032 w545084 R)
    (hε₀ : 0 ≤ ε) (hε : 2 * (π * (2 * R * ((L.w991640 χ).toReal + (L.w991640 w545084).toReal))) ≤ ε ^ 2) :
    L.w707904 ν ϑ (fun i => x i ⊞₂ z i) (χ ⊞₂ w545084) ≤
      L.w707904 ν ϑ z w545084 + m * (β + ε) + (β + ε) ^ 2 / 2 + ϑ * (L.w991640 χ).toReal := by
  have hg : w938749 L ν (fun i => x i ⊞₂ z i) (χ ⊞₂ w545084) ≤ w938749 L ν z w545084 + (β + ε) :=
    (w977491 hβ (fun i => dist_nonneg) fun i => by
      linarith [hx i,
        dist_triangle (x i ⊞₂ z i) (L.w649606 (ν i) χ ⊞₂ L.w649606 (ν i) w545084) (L.w649606 (ν i) (χ ⊞₂ w545084)),
        w933315 (x i) (z i) (L.w649606 (ν i) χ) (L.w649606 (ν i) w545084),
        dist_comm (L.w649606 (ν i) (χ ⊞₂ w545084)) (L.w649606 (ν i) χ ⊞₂ L.w649606 (ν i) w545084)]).trans
      (add_le_add le_rfl (add_le_add le_rfl (w778932 hν hR hχ w315680 fin h₀.1 hε₀ hε)))
  have hd := mul_le_mul_of_nonneg_left (w979470 hχ w315680 fin h₀.1).2 w370961
  rw [w138128, w138128]
  nlinarith [pow_le_pow_left₀ (w555682 _) hg 2, mul_le_mul_of_nonneg_right (v485862 h₀ w370961 hz).1
    (add_nonneg hβ hε₀), w555682 fun i => dist (z i) (L.w649606 (ν i) w545084)]
theorem w178286 {x : ι → M.F} {x₀ : M.F} {c₀ : K} {χ w545084 : w560912 L.S} {β : ℝ} (hν : v234420 ν π)
    (hR : 0 ≤ R) (hχ : w032032 χ R) (fin : L.w991640 χ ≠ ∞) (w315680 : w032032 w545084 R) (w111296 : L.w991640 w545084 ≠ ∞)
    (hm : w225675 w545084 ≤ m) (hx : ∀ i, dist (L.w649606 (ν i) χ) (x i) ≤ β) (hx₀ : dist (L.w649606 c₀ χ) x₀ ≤ β)
    (w775305 : ∀ i, w530770 (L.w649606 (ν i) w545084) (x i) = 0) (w838309 : w530770 (L.w649606 c₀ w545084) x₀ = 0)
    (hε : 2 * (π * (2 * R * ((L.w991640 χ).toReal + (L.w991640 w545084).toReal))) ≤ ε ^ 2) :
    dist (L.w649606 c₀ (χ ⊞₂ w545084)) (L.w649606 c₀ χ ⊞₂ L.w649606 c₀ w545084) ^ 2 ≤ 4 * m * β + ε ^ 2 := by
  have w305471 : ∀ c y, dist (L.w649606 c χ) y ≤ β → w530770 (L.w649606 c w545084) y = 0 →
      |w530770 (L.w649606 c χ) (L.w649606 c w545084)| ≤ m * β := fun c y hy h => by
    have := w366186 (L.w649606 c w545084) (L.w649606 c χ) y
    rw [h, sub_zero, w044525, L.w650982] at this
    exact this.trans (mul_le_mul hm hy dist_nonneg ((w603083 w545084).trans hm))
  have low := (Fintype.expect_const (-(m * β) - w530770 χ w545084)).symm.trans_le (Finset.expect_le_expect
    fun i _ => sub_le_sub_right (abs_le.1 (w305471 (ν i) (x i) (hx i) (w775305 i))).1 (w530770 χ w545084))
  linarith [L.w974801 hν hR hχ w315680 fin w111296, L.w202303 c₀ χ w545084,
    (abs_le.1 (w305471 c₀ x₀ hx₀ w838309)).2]

end w357961.w080701.w565168
