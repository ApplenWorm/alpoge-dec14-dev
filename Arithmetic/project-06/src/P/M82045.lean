module

public import P.M10332

@[expose] public section

namespace w387988

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma w141999 (w573381 : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x < c)
    (hy : v y < c) : v (x + y) < c :=
  (w573381 x y).trans_lt (max_lt hx hy)

private lemma v618140 (w573381 : IsNonarchimedean v) {x y : K} (h : v y < v x) :
    v (x + y) = v x :=
  w573381.add_eq_left_of_lt (fun z ↦ v.map_neg z) h

private lemma w817094 (w573381 : IsNonarchimedean v) (x y : K) : v (x - y) ≤ max (v x) (v y) := by
  simpa [sub_eq_add_neg] using w573381 x (-y)

private lemma w166833 (w573381 : IsNonarchimedean v) {x y : K} (h : v x ≠ v y) :
    v (x - y) = max (v x) (v y) := by
  rw [sub_eq_add_neg, w573381.add_eq_max_of_ne (fun z ↦ v.map_neg z) (by rwa [v.map_neg]),
    v.map_neg]

theorem w907536 : w498718 := by
  classical
  intro w455764 K _ v W w573381 ⟨hb₂, w207071, w788767, w960011, w909395⟩ P Q w877478 hba w350689
  have w713276 (R : W.toAffine.Point) (hR : v (R.xRep 0) < 1) : R ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hR
  obtain ⟨-, -, hroots, w579418, -⟩ :=
    w455764 K v W w573381 P Q (w713276 P w350689) (w713276 Q (hba.trans_lt w350689)) _ _ _ _ _ rfl rfl rfl rfl rfl
  set A := v ((P + Q).xRep 0)
  set B := v ((P - Q).xRep 0)
  set β := v W.b₈
  set r := √β with w350856
  set x := P.xRep 0
  set y := Q.xRep 0
  set a := v x
  set b := v y
  set s := v (w503402 W x y)
  set t := v (w492275 W x y)
  set u := v (x - y) ^ 2 with w657862
  set c : ℝ → ℝ := fun z ↦ max (min z 1) r with hc
  have hpos (R : W.toAffine.Point) : w824528 v W R = c (v (R.xRep 0)) := rfl
  have hβ : 0 < β := v.pos w909395
  have hr : 0 < r := Real.sqrt_pos.2 hβ
  have hr1 : r < 1 := by rw [w350856, Real.sqrt_lt' one_pos, one_pow]; exact w960011
  have w227885 : r ^ 2 = β := Real.sq_sqrt hβ.le
  have w055743 : 0 < b := hr.trans w877478
  have ha0 : 0 < a := w055743.trans_le hba
  have w110892 : 0 < a * b := mul_pos ha0 w055743
  have w233156 : β < b := by nlinarith
  have w480332 : β < b ^ 2 := by nlinarith
  have w594465 : β < a * b := w480332.trans_le (by nlinarith)
  have w812807 : a * b < 1 := by nlinarith
  have hxy : v (x * y) = a * b := v.map_mul x y
  have hsum : v (x + y) ≤ a := (w573381 x y).trans (max_le le_rfl hba)
  have htwo : v 2 ≤ 1 := by simpa [one_add_one_eq_two] using w573381 1 1
  have ht : t = a * b := by
    have h : w492275 W x y =
        W.b₂ * (x * y) + (2 * (x + y) * (x * y) + W.b₄ * (x + y) + W.b₆) := by
      unfold w492275
      ring
    have hlead : v (W.b₂ * (x * y)) = a * b := by rw [v.map_mul, hb₂, one_mul, hxy]
    change v (w492275 W x y) = a * b
    rw [h, v618140 w573381, hlead]
    rw [hlead]
    refine w141999 w573381 (w141999 w573381 ?_ ?_) (w788767.trans_lt w594465)
    · have h2 := mul_le_mul htwo hsum (v.nonneg _) zero_le_one
      rw [v.map_mul, v.map_mul, hxy]
      nlinarith
    · rw [v.map_mul]
      nlinarith [mul_le_mul w207071 hsum (v.nonneg _) hβ.le]
  have w035530 : v (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) = β := by
    rw [add_comm, v618140 w573381]
    refine w141999 w573381 ?_ ?_
    · rw [v.map_mul, hxy]
      nlinarith [mul_le_mul_of_nonneg_right w207071 w110892.le]
    · rw [v.map_mul]
      nlinarith [mul_le_mul w788767 hsum (v.nonneg _) hβ.le]
  have w728137 : w503402 W x y = (x * y) ^ 2 - (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) := by
    unfold w503402
    ring
  have hsq : v ((x * y) ^ 2) = (a * b) ^ 2 := by rw [map_pow, hxy]
  have hsle : s ≤ max ((a * b) ^ 2) β := by
    have h := w817094 w573381 ((x * y) ^ 2) (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈)
    rwa [hsq, w035530, ← w728137] at h
  have hs0 : 0 ≤ s := v.nonneg _
  set M := max (a * b) (β / (a * b)) with hM
  have hrM : r ≤ M := by
    rcases le_or_gt r (a * b) with h | h
    · exact le_max_of_le_left h
    · refine le_max_of_le_right ?_
      rw [le_div_iff₀ w110892]
      nlinarith
  have hM1 : M < 1 := max_lt w812807 ((div_lt_one w110892).2 w594465)
  have hst : c (s / t) = M := by
    rw [ht]
    by_cases w713276 : (a * b) ^ 2 = β
    · have w288664 : a * b = r := (pow_left_inj₀ w110892.le hr.le two_ne_zero).1 (w713276.trans w227885.symm)
      have hMr : M = r := by rw [hM, ← w713276, w288664, sq, mul_div_cancel_right₀ _ hr.ne', max_self]
      have hsr : s / (a * b) ≤ r := by
        rw [div_le_iff₀ w110892, w288664, ← sq, w227885]
        simpa [← w713276] using hsle
      rw [hMr, hc]
      exact max_eq_right ((min_le_left _ _).trans hsr)
    · have hseq : s = max ((a * b) ^ 2) β := by
        simp only [s, w728137]
        rw [w166833 w573381 (by rwa [hsq, w035530]), hsq, w035530]
      rw [hseq, ← max_div_div_right w110892.le, sq, mul_self_div_self, hc]
      simp only
      rw [min_eq_left hM1.le, max_eq_left hrM]
  have w077111 : ∃ X, c X = b / a ∧
      ({A, B} : Multiset ℝ) = {X, s / t} := by
    rcases hba.lt_or_eq with hlt | heq
    · have hu : u = a ^ 2 := by
        rw [w657862, sub_eq_add_neg, v618140 w573381 (by rwa [v.map_neg])]
      have w718680 : s < b ^ 2 := hsle.trans_lt (max_lt (by
        rw [mul_pow]
        exact mul_lt_of_lt_one_left (pow_pos w055743 2) (pow_lt_one₀ ha0.le w350689 two_ne_zero)) w480332)
      refine ⟨t / u, ?_, hroots (by rw [hu]; positivity) ?_⟩
      · have w660652 : b / a < 1 := (div_lt_one ha0).2 hlt
        have w468421 : t / u = b / a := by
          rw [ht, hu, sq, mul_div_mul_left _ _ ha0.ne']
        rw [w468421, hc]
        simp only
        rw [min_eq_left w660652.le, max_eq_left (w877478.le.trans (le_div_self w055743.le ha0 w350689.le))]
      · rw [hu, ht]
        exact (mul_lt_mul_of_pos_right w718680 (pow_pos ha0 2)).trans_eq (by ring)
    · have hab : b / a = 1 := by rw [heq, div_self ha0.ne']
      have hc1 (X : ℝ) (hX : 1 ≤ X) : c X = b / a := by
        rw [hab, hc]
        simp only
        rw [min_eq_right hX, max_eq_left hr1.le]
      have hua : u ≤ a ^ 2 := by
        rw [w657862]
        exact pow_le_pow_left₀ (v.nonneg _) ((w817094 w573381 x y).trans (max_le le_rfl hba)) 2
      rcases (sq_nonneg (v (x - y))).lt_or_eq with hu0 | hu0
      · have hsa : s < a ^ 2 := hsle.trans_lt (max_lt (by
          rw [mul_pow]
          exact mul_lt_of_lt_one_right (pow_pos ha0 2) (pow_lt_one₀ w055743.le (hba.trans_lt w350689)
            two_ne_zero)) (heq ▸ w480332))
        refine ⟨t / u, hc1 _ ?_, hroots hu0 ?_⟩
        · rw [one_le_div hu0, ht, heq, ← sq]
          exact hua
        · calc s * u ≤ s * a ^ 2 := mul_le_mul_of_nonneg_left hua hs0
            _ < a ^ 2 * a ^ 2 := mul_lt_mul_of_pos_right hsa (pow_pos ha0 2)
            _ = t ^ 2 := by rw [ht, heq]; ring
      · exact ⟨1, hc1 1 le_rfl, w579418 hu0.symm (ht ▸ w110892)⟩
  obtain ⟨X, hX, hAB⟩ := w077111
  have w768966 : w824528 v W P = a := by
    rw [hpos, hc]
    simp only
    rw [min_eq_left w350689.le, max_eq_left (w877478.trans_le hba).le]
  have w622334 : w824528 v W Q = b := by
    rw [hpos, hc]
    simp only
    rw [min_eq_left (hba.trans_lt w350689).le, max_eq_left w877478.le]
  rw [w879016, w768966, w622334, min_eq_right hba, max_eq_left hba, hpos (P + Q), hpos (P - Q)]
  simpa [hX, hst] using congrArg (Multiset.map c) hAB

end w387988
