module

public import P.M10332

@[expose] public section

namespace w387988

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma w263749 (w573381 : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ c) : v (x + y) ≤ c :=
  (w573381 x y).trans (max_le hx hy)

private lemma w844810 (w573381 : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ c) : v (x - y) ≤ c := by
  rw [sub_eq_add_neg]
  exact w263749 w573381 hx (by rwa [v.map_neg])

private lemma w212790 (w573381 : IsNonarchimedean v) {x y : K} (h : v y < v x) :
    v (x - y) = v x := by
  rw [sub_eq_add_neg]
  exact IsNonarchimedean.add_eq_left_of_lt (f_neg := fun z ↦ v.map_neg z)
    (h_lt := by rwa [v.map_neg]) (hna := w573381)

theorem w097499 : w714342 := by
  classical
  intro w455764 K _ v W w573381 ⟨hb₂, w207071, w788767, w960011, w909395⟩ P Q hP hQ
  set β := v W.b₈
  set r := √β with w350856
  have hβ : 0 < β := v.pos w909395
  have hr : 0 < r := Real.sqrt_pos.2 hβ
  have hr1 : r < 1 := by rw [w350856, Real.sqrt_lt' one_pos, one_pow]; exact w960011
  have w227885 : r ^ 2 = β := Real.sq_sqrt hβ.le
  have w795875 : β ≤ r := by nlinarith
  have hpos : ∀ R, w824528 v W R = max (min (v (R.xRep 0)) 1) r := fun _ ↦ rfl
  set q := max (v (Q.xRep 0)) r
  have hrq : r ≤ q := le_max_right _ _
  have w094685 : q < 1 := max_lt hQ hr1
  have hq : 0 < q := hr.trans_le hrq
  have w622334 : w824528 v W Q = q := by rw [hpos, min_eq_left hQ.le]
  suffices h : w824528 v W (P + Q) = q ∧ w824528 v W (P - Q) = q by
    have w768966 : w824528 v W P = 1 := by rw [hpos, min_eq_right hP, max_eq_left hr1.le]
    have w108663 : β / q ≤ q := by
      rw [div_le_iff₀ hq]
      nlinarith [mul_le_mul hrq hrq hr.le hq.le]
    rw [w879016, h.1, h.2, w768966, w622334, min_eq_right w094685.le, max_eq_left w094685.le, div_one,
      one_mul, max_eq_left w108663]
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [zero_add, zero_sub, hpos (-Q), Affine.Point.xRep_neg, ← hpos]
    exact ⟨w622334, w622334⟩
  have w307765 : Q ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hQ
  obtain ⟨hi, hii, -, -, -⟩ := w455764 K v W w573381 P Q hP0 w307765 _ _ _ _ _ rfl rfl rfl rfl rfl
  set x := P.xRep 0
  set y := Q.xRep 0
  set a := v x
  set b := v y
  have hb : 0 ≤ b := v.nonneg y
  have hba : b < a := hQ.trans_le hP
  have ha : 0 < a := hb.trans_lt hba
  have w158765 : a ≤ a ^ 2 := by nlinarith
  have w898854 : 1 ≤ a ^ 2 := by nlinarith
  have hab : a * b ≤ a ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hba.le ha.le]
  have hxy : v (x * y) = a * b := v.map_mul x y
  have hsum : v (x + y) ≤ a := w263749 w573381 le_rfl hba.le
  have hu : v (x - y) ^ 2 = a ^ 2 := by rw [w212790 w573381 hba]
  have hu0 : 0 < v (x - y) ^ 2 := by rw [hu]; positivity
  have w035530 : v (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) ≤ β * a ^ 2 := by
    refine w263749 w573381 (w263749 w573381 ?_ ?_) (le_mul_of_one_le_right hβ.le w898854)
    · rw [v.map_mul, hxy]
      exact (mul_le_mul_of_nonneg_right w207071 (mul_nonneg ha.le hb)).trans
        (mul_le_mul_of_nonneg_left hab hβ.le)
    · rw [v.map_mul]
      exact (mul_le_mul w788767 hsum (v.nonneg _) hβ.le).trans (mul_le_mul_of_nonneg_left w158765 hβ.le)
  have w728137 : w503402 W x y = (x * y) ^ 2 - (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) := by
    unfold w503402
    ring
  have htwo : v 2 ≤ 1 := by
    rw [← one_add_one_eq_two]
    exact w263749 w573381 v.map_one.le v.map_one.le
  have ht : v (w492275 W x y) ≤ q * v (x - y) ^ 2 := by
    have hbq : b ≤ q := le_max_left _ _
    have w003152 : a ^ 2 * b ≤ a ^ 2 * q := mul_le_mul_of_nonneg_left hbq (sq_nonneg a)
    rw [hu]
    unfold w492275
    refine w263749 w573381 (w263749 w573381 (w263749 w573381 ?_ ?_) ?_) ?_
    · rw [v.map_mul, v.map_mul, hxy]
      have := mul_le_mul_of_nonneg_right (mul_le_mul htwo hsum (v.nonneg _) zero_le_one)
        (mul_nonneg ha.le hb)
      linarith
    · rw [v.map_mul, hxy, hb₂, one_mul]
      linarith [mul_le_mul_of_nonneg_left hbq ha.le, mul_le_mul_of_nonneg_right w158765 hq.le]
    · rw [v.map_mul]
      linarith [mul_le_mul w207071 hsum (v.nonneg _) hβ.le, mul_le_mul w795875 w158765 ha.le hr.le,
        mul_le_mul_of_nonneg_right hrq (sq_nonneg a)]
    · linarith [le_mul_of_one_le_right hq.le w898854]
  rcases lt_or_ge r b with w877478 | w751357
  · have hqb : q = b := max_eq_left w877478.le
    have w480332 : β < b ^ 2 := by nlinarith [mul_lt_mul'' w877478 w877478 hr.le hr.le]
    have hs : v (w503402 W x y) = q ^ 2 * v (x - y) ^ 2 := by
      rw [w728137, w212790 w573381, map_pow, hxy, hu, hqb]
      · ring
      · rw [map_pow, hxy]
        linarith [mul_lt_mul_of_pos_left w480332 (pow_pos ha 2)]
    obtain ⟨hA, hB⟩ := hi q hq hu0 hs ht
    rw [hpos, hpos, hA, hB, min_eq_left w094685.le, max_eq_left hrq]
    exact ⟨rfl, rfl⟩
  · have hqr : q = r := max_eq_right w751357
    have hs : v (w503402 W x y) ≤ q ^ 2 * v (x - y) ^ 2 := by
      rw [w728137, hu, hqr, w227885]
      refine w844810 w573381 ?_ (by linarith)
      have hb2 : b ^ 2 ≤ β := by nlinarith [mul_le_mul w751357 w751357 hb hr.le]
      rw [map_pow, hxy]
      linarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg a)]
    obtain ⟨hA, hB⟩ := hii q hq hu0 hs ht
    have w822961 : ∀ R : W.toAffine.Point, v (R.xRep 0) ≤ q → w824528 v W R = q := by
      intro R hR
      rw [hpos, max_eq_right ((min_le_left _ _).trans (hR.trans hqr.le)), hqr]
    exact ⟨w822961 _ hA, w822961 _ hB⟩

end w387988
