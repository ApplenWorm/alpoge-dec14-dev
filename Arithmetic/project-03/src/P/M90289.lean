import P.M00430

noncomputable section

namespace w439130.w611278.w732448

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace w705159

open Polynomial

variable {F : Type} [Field F]

lemma v571768 {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b < 1) :
    v (a * b) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ha) hb

lemma v436379 {v : Valuation F ℝ≥0} {a b : F} (ha : v a < 1) (hb : v b < 1) :
    v (a + b) < 1 :=
  v.map_add_lt ha hb

lemma v441871 {v : Valuation F ℝ≥0} {a b : F} (ha : v a < 1) (hb : v b < 1) :
    v (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact v436379 ha (by rwa [Valuation.map_neg])

lemma w966547 {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a + b) ≤ 1 :=
  (v.map_add a b).trans (max_le ha hb)

lemma w146599 {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a - b) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact w966547 ha (by rwa [Valuation.map_neg])

lemma w023801 {v : Valuation F ℝ≥0} {a : F} (ha : v a ≤ 1) (k : ℕ) : v (a ^ k) ≤ 1 := by
  rw [map_pow]
  exact pow_le_one₀ zero_le ha

lemma v817523 {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a * b) ≤ 1 := by
  rw [map_mul]
  exact mul_le_one' ha hb

lemma w470070 {v : Valuation F ℝ≥0} (q : F[X]) (d : ℕ) (w795580 : q.natDegree ≤ d)
    (hc : ∀ i, v (q.coeff i) ≤ 1) (hd : v (q.coeff d) = 1) {z : F} (hz : q.eval z = 0) :
    v z ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hpos : v z ^ d ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt))
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le w795580), Finset.sum_range_succ] at hz
  have htop : v (q.coeff d * z ^ d) = v z ^ d := by rw [map_mul, hd, one_mul, map_pow]
  have w220781 : v (∑ i ∈ Finset.range d, q.coeff i * z ^ i) < v (q.coeff d * z ^ d) := by
    rw [htop]
    refine Valuation.map_sum_lt v hpos fun i hi => ?_
    rw [map_mul, map_pow]
    calc v (q.coeff i) * v z ^ i ≤ 1 * v z ^ i := mul_le_mul_of_nonneg_right (hc i) zero_le
      _ = v z ^ i := one_mul _
      _ < v z ^ d := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi)
  have := Valuation.map_add_eq_of_lt_right v w220781
  rw [hz, map_zero, htop] at this
  exact hpos this.symm

lemma w316710 {v : Valuation F ℝ≥0} {z b c : F} (hb : v b ≤ 1) (hc : v c ≤ 1)
    (h : z ^ 2 + b * z + c = 0) : v z ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h1 : v (b * z + c) ≤ v z := by
    refine (v.map_add _ _).trans (max_le ?_ (hc.trans hlt.le))
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le hb
  have h2 : v (z ^ 2) = v (b * z + c) := by
    rw [show z ^ 2 = -(b * z + c) by linear_combination h, Valuation.map_neg]
  rw [map_pow] at h2
  have h3 : v z < v z ^ 2 := by
    rw [sq]
    exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hlt) hlt
  exact absurd (h2 ▸ h1) (not_le.mpr h3)

def pp {R : Type*} [CommRing R] (a1 A2 w800264 w029086 : R) : R :=
  (a1 ^ 2 + 4 * A2) ^ 2 * a1 * w029086 - (a1 ^ 2 + 4 * A2) ^ 2 * A2 * w800264
    - 8 * a1 * (2 * w029086 + a1 * w800264) ^ 2 - 27 * w800264 ^ 3
    + 9 * (a1 ^ 2 + 4 * A2) * (2 * w029086 + a1 * w800264) * w800264

def v385319 {R : Type*} [CommRing R] (a1 A2 w800264 w029086 : R) : R :=
  (a1 ^ 2 + 4 * A2) ^ 2 * w029086 - 16 * (2 * w029086 + a1 * w800264) ^ 2

lemma w216014 {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : R)
    (h : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) :
    W.Δ = (2 * y + W.a₁ * x + W.a₃) *
        pp W.a₁ (W.a₂ + 3 * x) (2 * y + W.a₁ * x + W.a₃)
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) +
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) *
        v385319 W.a₁ (W.a₂ + 3 * x) (2 * y + W.a₁ * x + W.a₃)
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, pp, v385319]
  linear_combination (-(-(W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) ^ 3
    - 216 * (2 * y + W.a₁ * x + W.a₃) ^ 2
    - 432 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ - y ^ 2 - W.a₁ * x * y - W.a₃ * y)
    + 36 * (W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x))
      * (2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y)
        + W.a₁ * (2 * y + W.a₁ * x + W.a₃)))) * h

lemma w033780 {v : Valuation F ℝ≥0} {a b c d : F} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : v c ≤ 1) (hd : v d ≤ 1) : v (pp a b c d) ≤ 1 := by
  have e : v.integer.subtype (pp (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩) =
      pp a b c d := by
    simp only [pp, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rfl
  rw [← e]
  exact (pp (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩).2

lemma w158026 {v : Valuation F ℝ≥0} {a b c d : F} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : v c ≤ 1) (hd : v d ≤ 1) : v (v385319 a b c d) ≤ 1 := by
  have e : v.integer.subtype (v385319 (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩) =
      v385319 a b c d := by
    simp only [v385319, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rfl
  rw [← e]
  exact (v385319 (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩).2

lemma w573633 (v : Valuation F ℝ≥0) (k : ℤ) : v (algebraMap ℤ F k) ≤ 1 := by
  rw [eq_intCast]
  exact intCast_mem v.integer k

lemma w930688 [DecidableEq F] (hN : w387988.w328730) {v : Valuation F ℝ≥0}
    (W : WeierstrassCurve ℤ) (n : ℕ) (hn : v (n : F) = 1) {x y : F}
    (h : (W.baseChange F).toAffine.Nonsingular x y) (hP : n • Affine.Point.some x y h = 0) :
    v x ≤ 1 ∧ v y ≤ 1 := by
  have hP' : (n : ℤ) • Affine.Point.some x y h = 0 := by rw [natCast_zsmul]; exact hP
  have h0 := ((hN F (W.baseChange F) x y h n).1).1 (by convert hP')
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq] at h0
  have hx : v x ≤ 1 := by
    refine w470070 (((W.ΨSq n).map (algebraMap ℤ F))) ((n : ℤ).natAbs ^ 2 - 1)
      ((Polynomial.natDegree_map_le).trans (W.natDegree_ΨSq_le n)) (fun i => ?_) ?_ ?_
    · rw [Polynomial.coeff_map]; exact w573633 v _
    · rw [Polynomial.coeff_map, WeierstrassCurve.coeff_ΨSq]
      simp [hn]
    · exact h0
  refine ⟨hx, ?_⟩
  have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  have ha : ∀ k : ℤ, v (algebraMap ℤ F k) ≤ 1 := w573633 v
  refine w316710 (b := (W.baseChange F).a₁ * x + (W.baseChange F).a₃)
    (c := -(x ^ 3 + (W.baseChange F).a₂ * x ^ 2 + (W.baseChange F).a₄ * x
      + (W.baseChange F).a₆)) (w966547 (v817523 (ha _) hx) (ha _)) ?_ (by linear_combination heq)
  rw [Valuation.map_neg]
  exact w966547 (w966547 (w966547 (w023801 hx 3) (v817523 (ha _) (w023801 hx 2)))
    (v817523 (ha _) hx)) (ha _)

end w705159

theorem w705159 : w447591 := by
  intro hN F _ _ v W n x y x' y' h h' hΔ hn hP
  refine ⟨w705159.w930688 hN W n hn h hP, fun hP' hdx hdy => ?_⟩
  obtain ⟨hx, hy⟩ := w705159.w930688 hN W n hn h hP
  obtain ⟨hx', hy'⟩ := w705159.w930688 hN W n hn h' hP'
  have ha : ∀ k : ℤ, v (algebraMap ℤ F k) ≤ 1 := w705159.w573633 v
  have h1 : v (W.baseChange F).a₁ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁]; exact ha _
  have h2 : v (W.baseChange F).a₂ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂]; exact ha _
  have h3 : v (W.baseChange F).a₃ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃]; exact ha _
  have h4 : v (W.baseChange F).a₄ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄]; exact ha _
  by_contra w713276
  have hxy : ¬(x = x' ∧
      y = (W.baseChange F).toAffine.negY x' ((W.baseChange F).toAffine.negY x' y')) := by
    rw [WeierstrassCurve.Affine.negY_negY]
    exact fun e => w713276 ⟨e.1.symm, e.2.symm⟩
  have hsum : n • Affine.Point.some _ _ (WeierstrassCurve.Affine.nonsingular_add h
      ((WeierstrassCurve.Affine.nonsingular_neg x' y').mpr h') hxy) = 0 := by
    rw [← Affine.Point.add_some hxy (h₁ := h)
        (h₂ := (WeierstrassCurve.Affine.nonsingular_neg x' y').mpr h'),
      ← Affine.Point.neg_some h', smul_add, smul_neg, hP, hP',
      neg_zero, add_zero]
  have hx3 := (w705159.w930688 hN W n hn _ hsum).1
  set ℓ := (W.baseChange F).toAffine.slope x x' y ((W.baseChange F).toAffine.negY x' y') with w832117
  have hℓ : v ℓ ≤ 1 := by
    refine w705159.w316710 (b := (W.baseChange F).a₁)
      (c := -((W.baseChange F).toAffine.addX x x' ℓ + (W.baseChange F).a₂ + x + x')) h1 ?_ ?_
    · rw [Valuation.map_neg]
      exact w705159.w966547 (w705159.w966547
        (w705159.w966547 hx3 h2) hx) hx'
    · simp only [WeierstrassCurve.Affine.addX]
      ring
  have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  have heq' := (WeierstrassCurve.Affine.equation_iff x' y').mp h'.1
  have w740289 : v (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) < 1 ∧
      v (3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
        - (W.baseChange F).a₁ * y) < 1 := by
    have w252118 : v (x - x') < 1 := by rwa [Valuation.map_sub_swap]
    by_cases hX : x = x'
    · have w865456 : y ≠ y' := fun e => w713276 ⟨hX.symm, e.symm⟩
      have w707314 : y = (W.baseChange F).toAffine.negY x' y' :=
        (WeierstrassCurve.Affine.Y_eq_of_X_eq h.1 h'.1 hX).resolve_left w865456
      have w427030 : 2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ = -(y' - y) := by
        simp only [WeierstrassCurve.Affine.negY] at w707314
        linear_combination w707314 + (W.baseChange F).a₁ * hX
      have w874173 : v (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) < 1 := by
        rwa [w427030, Valuation.map_neg]
      have w350953 : 2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ ≠ 0 := by
        rw [w427030, neg_ne_zero, sub_ne_zero]
        exact fun e => w865456 e.symm
      have w286368 : y ≠ (W.baseChange F).toAffine.negY x' ((W.baseChange F).toAffine.negY x' y') := by
        rw [WeierstrassCurve.Affine.negY_negY]; exact w865456
      have w721173 := WeierstrassCurve.Affine.slope_of_Y_ne hX w286368
      rw [← w832117] at w721173
      have hden : y - (W.baseChange F).toAffine.negY x y =
          2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ := by
        simp only [WeierstrassCurve.Affine.negY]; ring
      rw [hden] at w721173
      have w848249 : 3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
          - (W.baseChange F).a₁ * y =
            ℓ * (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) := by
        rw [w721173, div_mul_cancel₀ _ w350953]
      exact ⟨w874173, by rw [w848249]; exact w705159.v571768 hℓ w874173⟩
    · have hd : x - x' ≠ 0 := sub_ne_zero.mpr hX
      have w721173 := WeierstrassCurve.Affine.slope_of_X_ne (W := (W.baseChange F).toAffine)
        (y₁ := y) (y₂ := (W.baseChange F).toAffine.negY x' y') hX
      rw [← w832117] at w721173
      have hl : ℓ * (x - x') = y - (W.baseChange F).toAffine.negY x' y' := by
        rw [w721173, div_mul_cancel₀ _ hd]
      have w417329 : (W.baseChange F).toAffine.negY x' y' = y + ℓ * (x' - x) := by
        linear_combination hl
      have w922465 := (WeierstrassCurve.Affine.equation_iff _ _).mp
        ((WeierstrassCurve.Affine.nonsingular_neg x' y').mpr h').1
      rw [w417329] at w922465
      simp only [WeierstrassCurve.Affine.negY] at hl
      have w427030 : 2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ =
          ℓ * (x - x') - (y' - y) - (W.baseChange F).a₁ * (x' - x) := by
        linear_combination -hl
      have w874173 : v (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) < 1 := by
        rw [w427030]
        exact w705159.v441871 (w705159.v441871
          (w705159.v571768 hℓ w252118) hdy) (w705159.v571768 h1 hdx)
      have w036682 : (x' - x) * (3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
          - (W.baseChange F).a₁ * y - ℓ * (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃)
          - (x' - x) * (ℓ ^ 2 + (W.baseChange F).a₁ * ℓ - 3 * x - (x' - x) - (W.baseChange F).a₂))
          = 0 := by
        linear_combination heq - w922465
      have w848249 := (mul_eq_zero.mp w036682).resolve_left (sub_ne_zero.mpr (Ne.symm hX))
      have w814470 : 3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
          - (W.baseChange F).a₁ * y = ℓ * (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃)
          + (ℓ ^ 2 + (W.baseChange F).a₁ * ℓ - 3 * x - (x' - x) - (W.baseChange F).a₂)
            * (x' - x) := by
        linear_combination w848249
      refine ⟨w874173, ?_⟩
      rw [w814470]
      refine w705159.v436379 (w705159.v571768 hℓ w874173)
        (w705159.v571768 ?_ hdx)
      have w480935 : v (3 * x) ≤ 1 :=
        w705159.v817523 (by simpa using w705159.w573633 v 3) hx
      exact w705159.w146599 (w705159.w146599 (w705159.w146599
        (w705159.w966547 (w705159.w023801 hℓ 2)
          (w705159.v817523 h1 hℓ)) w480935) (w705159.w146599 hx' hx)) h2
  have hD := w705159.w216014 (W.baseChange F) x y heq
  have w870431 : (W.baseChange F).Δ = algebraMap ℤ F W.Δ := WeierstrassCurve.map_Δ _ _
  rw [w870431, eq_intCast] at hD
  have hA2 : v ((W.baseChange F).a₂ + 3 * x) ≤ 1 := w705159.w966547 h2
    (w705159.v817523 (by simpa using w705159.w573633 v 3) hx)
  have hpp := w705159.w033780 h1 hA2 w740289.1.le w740289.2.le
  have w985840 := w705159.w158026 h1 hA2 w740289.1.le w740289.2.le
  have hlt : v ((W.Δ : ℤ) : F) < 1 := by
    rw [hD]
    refine w705159.v436379 ?_ ?_
    · rw [mul_comm]
      exact w705159.v571768 hpp w740289.1
    · rw [mul_comm]
      exact w705159.v571768 w985840 w740289.2
  rw [hΔ] at hlt
  exact lt_irrefl _ hlt

end w439130.w611278.w732448
