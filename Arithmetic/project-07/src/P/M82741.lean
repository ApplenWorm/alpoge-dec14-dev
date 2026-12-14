module

public import P.M10332

public section

namespace w387988

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma w765504 (w573381 : IsNonarchimedean v) (x y : K) :
    v (x - y) ≤ max (v x) (v y) := by
  simpa [sub_eq_add_neg] using w573381 x (-y)

private lemma w278236 (w573381 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hW : w689465 v W) {x y : K} (hx : v x < 1) (hy : v y ≤ √(v W.b₈)) :
    v (w503402 W x y) = v W.b₈ ∧ v (w492275 W x y) ≤ max (v x * v y) (v W.b₈) := by
  obtain ⟨hb₂, w207071, w788767, w529226, w960011⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos w960011
  have hr0 : 0 < √(v W.b₈) := Real.sqrt_pos.2 hβ
  have hr : √(v W.b₈) ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hr1 : √(v W.b₈) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using w529226
  have ha := v.nonneg x
  have hb := v.nonneg y
  have hs1 : v (x + y) < 1 := (w573381 x y).trans_lt (max_lt hx (hy.trans_lt hr1))
  have hs0 := v.nonneg (x + y)
  have h2 : v 2 ≤ 1 := by simpa [one_add_one_eq_two] using w573381 1 1
  have hab : v x * v y < √(v W.b₈) := by nlinarith
  have w110892 := mul_nonneg ha hb
  have w812807 : v x * v y < 1 := hab.trans hr1
  have w220781 : v ((x * y) ^ 2 - W.b₄ * (x * y) - W.b₆ * (x + y)) < v (-W.b₈) := by
    rw [v.map_neg]
    refine (w765504 w573381 _ _).trans_lt
      (max_lt ((w765504 w573381 _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · simp only [map_pow, map_mul]
      nlinarith [mul_self_lt_mul_self w110892 hab]
    · simp only [map_mul]
      nlinarith [v.nonneg W.b₄]
    · simp only [map_mul]
      nlinarith [v.nonneg W.b₆]
  refine ⟨?_, ?_⟩
  · have h := w573381.add_eq_right_of_lt (fun z ↦ v.map_neg z) w220781
    rwa [v.map_neg, ← sub_eq_add_neg] at h
  · rw [w492275]
    refine (w573381 _ _).trans (max_le ((w573381 _ _).trans (max_le ((w573381 _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · simp only [map_mul]
      have h2s := mul_le_mul h2 hs1.le hs0 zero_le_one
      exact le_max_of_le_left (by nlinarith [v.nonneg (2 : K)])
    · simp only [map_mul, hb₂, one_mul]
      exact le_max_left _ _
    · simp only [map_mul]
      exact le_max_of_le_right (by nlinarith [v.nonneg W.b₄])
    · exact le_max_of_le_right w788767

theorem w595022 : w209791 := by
  unfold w209791 w301441
  intro w455764 K _ v W w573381 hW P Q hP hQ
  obtain ⟨hs, ht⟩ := w278236 w573381 hW hP hQ
  have hβ : 0 < v W.b₈ := v.pos hW.2.2.2.2
  have w195375 : v W.b₈ < 1 := hW.2.2.2.1
  set r := √(v W.b₈) with w125413
  have hr0 : 0 < r := Real.sqrt_pos.2 hβ
  have hr : r ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hr1 : r < 1 := by rw [w125413, Real.sqrt_lt' one_pos]; simpa using w195375
  have w713276 (R : W.toAffine.Point) (hR : v (R.xRep 0) < 1) : R ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hR
  obtain ⟨h_eq, -, -, -, h_one⟩ :=
    w455764 K v W w573381 P Q (w713276 P hP) (w713276 Q (hQ.trans_lt hr1)) _ _ _ _ _ rfl rfl rfl rfl rfl
  have w622334 : w824528 v W Q = r := by
    rw [w824528, min_eq_left (hQ.trans hr1.le)]
    exact max_eq_right hQ
  set a := v (P.xRep 0)
  have hb := v.nonneg (Q.xRep 0)
  rw [w879016, w622334]
  rcases le_or_gt a r with w870350 | w870350
  · have hu : v (P.xRep 0 - Q.xRep 0) ^ 2 ≤ v W.b₈ := by
      rw [← hr]
      exact pow_le_pow_left₀ (v.nonneg _) ((w765504 w573381 _ _).trans (max_le w870350 hQ)) 2
    have hab : a * v (Q.xRep 0) ≤ v W.b₈ := by nlinarith [v.nonneg (P.xRep 0)]
    obtain ⟨h1, h2⟩ := h_one (by rw [hs]; exact hβ) (by rw [hs]; exact ht.trans (max_le hab le_rfl))
      (by rw [hs]; exact hu)
    have hpos (R : W.toAffine.Point) (hR : 1 ≤ v (R.xRep 0)) : w824528 v W R = 1 := by
      rw [w824528, min_eq_right hR]
      exact max_eq_left hr1.le
    have w768966 : w824528 v W P = r := by
      rw [w824528, min_eq_left hP.le]
      exact max_eq_right w870350
    have w227885 : r * r = v W.b₈ := by rw [← sq, hr]
    rw [w768966, hpos _ h1, hpos _ h2, min_self, max_self, div_self hr0.ne', w227885,
      div_self hβ.ne', max_eq_right w195375.le]
  · have ha0 : 0 < a := hr0.trans w870350
    have hdiff : v (P.xRep 0 - Q.xRep 0) = a := by
      rw [sub_eq_add_neg]
      exact w573381.add_eq_left_of_lt (fun z ↦ v.map_neg z) (by rw [v.map_neg]; exact hQ.trans_lt w870350)
    have hra : r / a < 1 := (div_lt_one ha0).2 w870350
    have hle : a * r ≤ r / a := by
      rw [le_div_iff₀ ha0]
      have w824370 : a * a < 1 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right w824370 hr0]
    have hsum : v (w492275 W (P.xRep 0) (Q.xRep 0)) ≤ a * r :=
      ht.trans (max_le (by nlinarith) (by nlinarith))
    have w433841 : r / a * a ^ 2 = a * r := by
      rw [div_mul_eq_mul_div, div_eq_iff ha0.ne']
      ring
    obtain ⟨h1, h2⟩ := h_eq (r / a) (div_pos hr0 ha0) (by rw [hdiff]; positivity)
      (by rw [hs, hdiff, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ha0.ne'), hr])
      (by rw [hdiff, w433841]; exact hsum)
    have hpos (R : W.toAffine.Point) (hR : v (R.xRep 0) = r / a) : w824528 v W R = r / a := by
      rw [w824528, hR, min_eq_left hra.le]
      exact max_eq_left (le_div_self hr0.le ha0 hP.le)
    have w768966 : w824528 v W P = a := by
      rw [w824528, min_eq_left hP.le]
      exact max_eq_left w870350.le
    have w485219 : v W.b₈ / (a * r) = r / a := by
      rw [← hr, div_eq_div_iff (by positivity) ha0.ne']
      ring
    rw [w768966, hpos _ h1, hpos _ h2, min_eq_right w870350.le, max_eq_left w870350.le, w485219,
      max_eq_right hle]

end w387988
