module
public import P.M61370

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma w813312 {b c : WithZero (Multiplicative ℤ)} (hc : c ≠ 0)
    (h : b * c ≤ c) : b ≤ 1 := by
  have h' := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_assoc, mul_inv_cancel₀ hc, mul_one] at h'

open Classical in
theorem w855281 (hW : w136318 val W) {P Q : W.toAffine.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (hxP : 1 < val (P.xRep 0)) (hxQ : val (Q.xRep 0) ≤ 1) :
    val ((P + Q).xRep 0) ≤ 1 := by
  set x := P.xRep 0 with w366543
  set y := Q.xRep 0 with w964859
  set a := val x with w112074
  have w350689 : 1 ≤ a := hxP.le
  have hya : val y ≤ a := hxQ.trans w350689
  have hyx : val y < val x := hxQ.trans_lt hxP
  have hxy : x ≠ y := fun h => hyx.ne (by rw [h])
  have ha0 : a ≠ 0 := ne_of_gt (zero_lt_one.trans hxP)
  have w824370 : a ≤ a * a := le_mul_of_one_le_left' w350689
  have w824381 : 1 ≤ a * a := w350689.trans w824370
  have h2 : val (2 : K) = 1 := hW.w215520
  have h4 : val (4 : K) = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hb₂ : W.b₂ = 0 := by simp [WeierstrassCurve.b₂, hW.a₁_eq, hW.a₂_eq]
  have w207071 : W.b₄ = 2 * W.a₄ := by simp [WeierstrassCurve.b₄, hW.a₁_eq, hW.a₃_eq]
  have w788767 : W.b₆ = 4 * W.a₆ := by simp [WeierstrassCurve.b₆, hW.a₃_eq]
  have w960011 : W.b₈ = -W.a₄ ^ 2 := by
    simp [WeierstrassCurve.b₈, hW.a₁_eq, hW.a₂_eq, hW.a₃_eq]
  have hsum : val (x + y) ≤ a := Valuation.map_add_le _ le_rfl hya
  have w728137 : val (x * y) ≤ a := by
    rw [map_mul]
    simpa using mul_le_mul' (le_refl a) hxQ
  have w445722 : val (2 * W.a₄) ≤ 1 := by rw [map_mul, h2, one_mul]; exact hW.w835782
  have w876055 : val (4 * W.a₆) ≤ 1 := by rw [map_mul, h4, one_mul]; exact hW.w334122
  have hs : val (w492275 W x y) ≤ a * a := by
    unfold w492275
    rw [hb₂, w207071, w788767]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
    · rw [map_mul, map_mul, h2, one_mul]
      exact mul_le_mul' hsum w728137
    · simp
    · rw [map_mul]
      exact (mul_le_mul' w445722 hsum).trans (by rw [one_mul]; exact w824370)
    · exact w876055.trans w824381
  have ht : val (w503402 W x y) ≤ a * a := by
    unfold w503402
    rw [w207071, w788767, w960011]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · rw [map_pow, sq]
      exact mul_le_mul' w728137 w728137
    · rw [map_mul]
      exact (mul_le_mul' w445722 w728137).trans (by rw [one_mul]; exact w824370)
    · rw [map_mul]
      exact (mul_le_mul' w876055 hsum).trans (by rw [one_mul]; exact w824370)
    · rw [Valuation.map_neg, map_pow, sq]
      exact (mul_le_mul' hW.w835782 hW.w835782).trans (by rw [one_mul]; exact w824381)
  have hU : val ((x - y) ^ 2) = a * a := by
    rw [map_pow, sq, Valuation.map_sub_eq_of_lt_left _ hyx]
  have w639430 : a * a ≠ 0 := mul_ne_zero ha0 ha0
  obtain ⟨hr₁, hr₂⟩ := w229940 W hP hQ hxy
  set X := (P + Q).xRep 0
  set X' := (P - Q).xRep 0
  have w477127 : val (X + X') ≤ 1 := by
    refine w813312 w639430 ?_
    rw [← hU, ← map_mul, hr₁, hU]
    exact hs
  have w827978 : val (X * X') ≤ 1 := by
    refine w813312 w639430 ?_
    rw [← hU, ← map_mul, hr₂, hU]
    exact ht
  by_contra hX
  rw [not_le] at hX
  by_cases hXe : val X' = val X
  · rw [map_mul, hXe] at w827978
    exact (one_lt_mul'' hX hX).not_ge w827978
  · rw [Valuation.map_add_of_distinct_val _ (Ne.symm hXe)] at w477127
    exact (hX.trans_le (le_max_left _ _)).not_ge w477127

open Classical in
theorem w419911.v121055 (hW : w136318 val W) {S T : W.toAffine.Point}
    (hS : w419911 val S) (hT : w419911 val T) :
    w419911 val (S - T) := by
  rcases hT with rfl | hT
  · simpa using hS
  have w404670 : T ≠ 0 := by
    rintro rfl
    simp at hT
  by_contra hST
  unfold w419911 at hST
  push Not at hST
  obtain ⟨w117785, w762775⟩ := hST
  rcases hS with rfl | hS
  · rw [zero_sub, Affine.Point.xRep_neg] at w762775
    exact hT.not_ge w762775
  · have e : T + (S - T) = S := by abel
    have h := w855281 hW            w404670 w117785 hT w762775
    rw [e] at h
    exact hS.not_ge h

end w387988
