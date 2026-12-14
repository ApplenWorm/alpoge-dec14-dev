module

public import P.M56960

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve
open scoped NNReal

section Algebra

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L] (W : WeierstrassCurve L)

private noncomputable def w987397 (R : W.toAffine.Point) : L :=
  12 * R.xRep 0 + W.b₂ * R.xRep 1

private noncomputable def w367760 (R : W.toAffine.Point) : L :=
  R.xRep 1 / w987397 W R

private def w372166 (s t u : L) : L :=
  s ^ 2 + 6 * W.c₄ * s * u + 8 * W.c₆ * t * u + 9 * W.c₄ ^ 2 * u ^ 2

private def w666824 (s t u : L) : L :=
  2 * t * s - 6 * W.c₄ * t * u - 8 * W.c₆ * u ^ 2

private def w679219 (s t u : L) : L :=
  t ^ 2 - 4 * s * u

private lemma w432826 (P Q : W.toAffine.Point) : ∃ μ : L, μ ≠ 0 ∧
    μ * (w987397 W (P + Q) * w987397 W (P - Q)) =
      w372166 W (w987397 W P * w987397 W Q)
        (w987397 W P * Q.xRep 1 + P.xRep 1 * w987397 W Q) (P.xRep 1 * Q.xRep 1) ∧
    μ * (w987397 W (P + Q) * (P - Q).xRep 1 + (P + Q).xRep 1 * w987397 W (P - Q)) =
      w666824 W (w987397 W P * w987397 W Q)
        (w987397 W P * Q.xRep 1 + P.xRep 1 * w987397 W Q) (P.xRep 1 * Q.xRep 1) ∧
    μ * ((P + Q).xRep 1 * (P - Q).xRep 1) =
      w679219 (w987397 W P * w987397 W Q)
        (w987397 W P * Q.xRep 1 + P.xRep 1 * w987397 W Q) (P.xRep 1 * Q.xRep 1) := by
  obtain ⟨τ, hτ, h⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Affine.Point.sym2x_eq, addSubMap, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, map_sub,
    map_pow, MvPolynomial.eval_X, map_mul, MvPolynomial.eval_C, Matrix.cons_val,
    Matrix.cons_val_one, map_add] at h0 h1 h2
  refine ⟨144 * τ, mul_ne_zero (by norm_num) hτ, ?_, ?_, ?_⟩
  · simp only [w987397, w372166, c₄, c₆]
    linear_combination 144 * (144 * h0 + 12 * W.b₂ * h1 + W.b₂ ^ 2 * h2) -
      5184 * (P.xRep 1 * Q.xRep 1) ^ 2 * W.b_relation
  · simp only [w987397, w666824, c₄, c₆]
    linear_combination 144 * (12 * h1 + 2 * W.b₂ * h2)
  · simp only [w987397, w679219]
    linear_combination 144 * h2

end Algebra

section w769579

variable {L : Type*} [Field L] {W : WeierstrassCurve L} {f : AbsoluteValue L ℝ}

private lemma w297446 (hf : IsNonarchimedean f) {a b : L} {c : ℝ} (ha : f a ≤ c)
    (hb : f b ≤ c) : f (a + b) ≤ c :=
  (hf a b).trans (max_le ha hb)

private lemma w854814 (hf : IsNonarchimedean f) {a b : L} {c : ℝ} (ha : f a ≤ c)
    (hb : f b ≤ c) : f (a - b) ≤ c := by
  rw [sub_eq_add_neg]
  exact w297446 hf ha (by rwa [map_neg_eq_map])

private lemma w150343 (hf : IsNonarchimedean f) (n : ℕ) : f n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact w297446 hf ih (by simp)

private lemma w252599 (hf : IsNonarchimedean f) (n : ℕ) [n.AtLeastTwo] :
    f (OfNat.ofNat n : L) ≤ 1 := by
  exact w150343 hf n

private lemma w790025 [CharZero L] [DecidableEq L] (hf : IsNonarchimedean f) {ρ e : ℝ}
    (hρ : 0 < ρ)
    (h4 : f W.c₄ ≤ ρ ^ 4) (w911673 : f W.c₆ ≤ ρ ^ 6) (he : ρ ^ 2 * e < 1)
    {R Q : W.toAffine.Point} (hR : w987397 W R ≠ 0) (hQ : w987397 W Q ≠ 0)
    (w924505 : f (w367760 W R) ≤ e) (hQe : f (w367760 W Q) ≤ e) :
    w987397 W (R + Q) ≠ 0 ∧ w987397 W (R - Q) ≠ 0 ∧
      f (w367760 W (R + Q) + w367760 W (R - Q) -
        2 * (w367760 W R + w367760 W Q)) ≤ ρ ^ 4 * e ^ 3 := by
  obtain ⟨μ, hμ, h0, h1, -⟩ := w432826 W R Q
  have w593010 : R.xRep 1 = w367760 W R * w987397 W R := (div_mul_cancel₀ _ hR).symm
  have hQx : Q.xRep 1 = w367760 W Q * w987397 W Q := (div_mul_cancel₀ _ hQ).symm
  rw [w593010, hQx] at h0 h1
  set a := w987397 W R
  set b := w987397 W Q
  set w963894 := w367760 W R
  set w467260 := w367760 W Q
  set S := w963894 + w467260 with hS
  set T := w963894 * w467260 with hT
  set w586492 := 1 + 6 * W.c₄ * T + 8 * W.c₆ * S * T + 9 * W.c₄ ^ 2 * T ^ 2 with hg0
  set g1 := 2 * S - 6 * W.c₄ * S * T - 8 * W.c₆ * T ^ 2 with hg1
  have e0 : μ * (w987397 W (R + Q) * w987397 W (R - Q)) = (a * b) ^ 2 * w586492 := by
    rw [h0]; simp only [w372166, hg0, hS, hT]; ring
  have e1 : μ * (w987397 W (R + Q) * (R - Q).xRep 1 + (R + Q).xRep 1 * w987397 W (R - Q)) =
      (a * b) ^ 2 * g1 := by
    rw [h1]; simp only [w666824, hg1, hS, hT]; ring
  have he0 : 0 ≤ e := (AbsoluteValue.nonneg _ _).trans w924505
  have hr0 : 0 ≤ ρ ^ 2 * e := by positivity
  have w427920 : f S ≤ e := w297446 hf w924505 hQe
  have w298886 : f T ≤ e ^ 2 := by
    rw [map_mul, sq]
    exact mul_le_mul w924505 hQe (AbsoluteValue.nonneg _ _) he0
  have w816711 := AbsoluteValue.nonneg f W.c₄
  have w182488 := AbsoluteValue.nonneg f W.c₆
  have w550467 := AbsoluteValue.nonneg f S
  have w754668 := AbsoluteValue.nonneg f T
  have hr1 : ρ ^ 2 * e ≤ 1 := he.le
  have t1 : f (6 * W.c₄ * T) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul]
    calc f 6 * f W.c₄ * f T ≤ 1 * ρ ^ 4 * e ^ 2 := by
          gcongr
          exact w252599 hf 6
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr
      _ = ρ ^ 2 * e := mul_one _
  have t2 : f (8 * W.c₆ * S * T) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul, map_mul]
    calc f 8 * f W.c₆ * f S * f T ≤ 1 * ρ ^ 6 * e * e ^ 2 := by
          gcongr
          exact w252599 hf 8
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) ^ 2 := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 2 * e := mul_one _
  have w823203 : f (9 * W.c₄ ^ 2 * T ^ 2) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul, map_pow, map_pow]
    calc f 9 * f W.c₄ ^ 2 * f T ^ 2 ≤ 1 * (ρ ^ 4) ^ 2 * (e ^ 2) ^ 2 := by
          gcongr
          exact w252599 hf 9
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) ^ 3 := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 2 * e := mul_one _
  have w623093 : f (w586492 - 1) ≤ ρ ^ 2 * e := by
    have : w586492 - 1 = 6 * W.c₄ * T + 8 * W.c₆ * S * T + 9 * W.c₄ ^ 2 * T ^ 2 := by
      rw [hg0]; ring
    rw [this]
    exact w297446 hf (w297446 hf t1 t2) w823203
  have w412307 : 1 ≤ f w586492 := by
    by_contra hlt
    rw [not_le] at hlt
    have : f (w586492 - (w586492 - 1)) ≤ max (f w586492) (ρ ^ 2 * e) :=
      w854814 hf (le_max_left _ _) (w623093.trans (le_max_right _ _))
    rw [sub_sub_cancel, map_one] at this
    exact absurd this (not_le.mpr (max_lt hlt he))
  have w432484 : w586492 ≠ 0 := by
    intro h
    rw [h, map_zero] at w412307
    linarith
  have hab : (a * b) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero hR hQ)
  have w728137 : w987397 W (R + Q) * w987397 W (R - Q) ≠ 0 := by
    intro h
    rw [h, mul_zero] at e0
    exact mul_ne_zero hab w432484 e0.symm
  have w022392 := left_ne_zero_of_mul w728137
  have w684053 := right_ne_zero_of_mul w728137
  refine ⟨w022392, w684053, ?_⟩
  have w036682 : (w367760 W (R + Q) + w367760 W (R - Q)) * w586492 = g1 := by
    have h' : (w367760 W (R + Q) + w367760 W (R - Q)) * ((a * b) ^ 2 * w586492) =
        (a * b) ^ 2 * g1 := by
      rw [← e0, ← e1]
      simp only [w367760]
      field_simp
      ring
    have h'' : (a * b) ^ 2 * ((w367760 W (R + Q) + w367760 W (R - Q)) * w586492) =
        (a * b) ^ 2 * g1 := by
      rw [← h']; ring
    exact mul_left_cancel₀ hab h''
  have hdiff : w367760 W (R + Q) + w367760 W (R - Q) - 2 * (w963894 + w467260) =
      (g1 - 2 * S * w586492) / w586492 := by
    rw [eq_div_iff w432484, sub_mul, w036682]
  have hnum : g1 - 2 * S * w586492 = -(18 * W.c₄ * S * T) - 8 * W.c₆ * T ^ 2 -
      16 * W.c₆ * S ^ 2 * T - 18 * W.c₄ ^ 2 * S * T ^ 2 := by
    rw [hg0, hg1]; ring
  have u1 : f (18 * W.c₄ * S * T) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul]
    calc f 18 * f W.c₄ * f S * f T ≤ 1 * ρ ^ 4 * e * e ^ 2 := by
          gcongr
          exact w252599 hf 18
      _ = ρ ^ 4 * e ^ 3 := by ring
  have w780697 : f (8 * W.c₆ * T ^ 2) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_pow]
    calc f 8 * f W.c₆ * f T ^ 2 ≤ 1 * ρ ^ 6 * (e ^ 2) ^ 2 := by
          gcongr
          exact w252599 hf 8
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have w991243 : f (16 * W.c₆ * S ^ 2 * T) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul, map_pow]
    calc f 16 * f W.c₆ * f S ^ 2 * f T ≤ 1 * ρ ^ 6 * e ^ 2 * e ^ 2 := by
          gcongr
          exact w252599 hf 16
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have u4 : f (18 * W.c₄ ^ 2 * S * T ^ 2) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul, map_pow, map_pow]
    calc f 18 * f W.c₄ ^ 2 * f S * f T ^ 2 ≤ 1 * (ρ ^ 4) ^ 2 * e * (e ^ 2) ^ 2 := by
          gcongr
          exact w252599 hf 18
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) ^ 2 := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have w308787 : f (g1 - 2 * S * w586492) ≤ ρ ^ 4 * e ^ 3 := by
    rw [hnum]
    refine w854814 hf (w854814 hf (w854814 hf ?_ w780697) w991243) u4
    rwa [map_neg_eq_map]
  rw [hdiff, map_div₀]
  calc f (g1 - 2 * S * w586492) / f w586492 ≤ f (g1 - 2 * S * w586492) / 1 := by
        gcongr
    _ ≤ ρ ^ 4 * e ^ 3 := by rw [div_one]; exact w308787

end w769579

section w476159

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L] {W : WeierstrassCurve L}
  {f : AbsoluteValue L ℝ}

private lemma w015803 (hf : IsNonarchimedean f) {ρ : ℝ} (hρ : 0 < ρ)
    (h4 : f W.c₄ ≤ ρ ^ 4) (w911673 : f W.c₆ ≤ ρ ^ 6) {P : W.toAffine.Point}
    (hP : w987397 W P ≠ 0) (hPs : ρ ^ 2 * f (w367760 W P) < 1) (n : ℕ) :
    w987397 W (n • P) ≠ 0 ∧
      f (w367760 W (n • P) - (n : L) ^ 2 * w367760 W P) ≤
        ρ ^ 4 * f (w367760 W P) ^ 3 := by
  set e := f (w367760 W P) with he
  have he0 : 0 ≤ e := AbsoluteValue.nonneg _ _
  have hr0 : 0 ≤ ρ ^ 2 * e := by positivity
  have small : ∀ (R : W.toAffine.Point) (k : ℕ),
      f (w367760 W R - (k : L) ^ 2 * w367760 W P) ≤ ρ ^ 4 * e ^ 3 →
        f (w367760 W R) ≤ e := by
    intro R k hR
    have hsplit : w367760 W R = (w367760 W R - (k : L) ^ 2 * w367760 W P) +
        (k : L) ^ 2 * w367760 W P := by ring
    rw [hsplit]
    refine w297446 hf (hR.trans ?_) ?_
    · calc ρ ^ 4 * e ^ 3 = e * (ρ ^ 2 * e) ^ 2 := by ring
        _ ≤ e * 1 := by gcongr; exact pow_le_one₀ hr0 hPs.le
        _ = e := mul_one e
    · rw [map_mul, map_pow, ← he]
      calc f (k : L) ^ 2 * e ≤ 1 * e := by
            gcongr
            exact pow_le_one₀ (AbsoluteValue.nonneg _ _) (w150343 hf k)
        _ = e := one_mul e
  have pair : ∀ k : ℕ, (w987397 W (k • P) ≠ 0 ∧
      f (w367760 W (k • P) - (k : L) ^ 2 * w367760 W P) ≤ ρ ^ 4 * e ^ 3) ∧
      (w987397 W ((k + 1) • P) ≠ 0 ∧
      f (w367760 W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * w367760 W P) ≤
        ρ ^ 4 * e ^ 3) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp [w987397]
      · have h0 : w367760 W ((0 : ℕ) • P) - ((0 : ℕ) : L) ^ 2 * w367760 W P = 0 := by
          simp [w367760]
        rw [h0, map_zero]
        positivity
      · simpa using hP
      · have h1 : w367760 W ((0 + 1 : ℕ) • P) - ((0 + 1 : ℕ) : L) ^ 2 * w367760 W P =
            0 := by
          simp
        rw [h1, map_zero]
        positivity
    | succ k ih =>
      obtain ⟨⟨-, hk⟩, ⟨w409520, w578897⟩⟩ := ih
      refine ⟨⟨w409520, w578897⟩, ?_⟩
      obtain ⟨w022392, -, hE⟩ :=
        w790025 hf hρ h4 w911673 hPs (R := (k + 1) • P) (Q := P) w409520 hP
        (small _ _ w578897) le_rfl
      have e1 : (k + 1) • P + P = (k + 1 + 1) • P := (succ_nsmul P (k + 1)).symm
      have e2 : (k + 1) • P - P = k • P := by rw [succ_nsmul, add_sub_cancel_right]
      rw [e1, e2] at hE
      rw [e1] at w022392
      refine ⟨w022392, ?_⟩
      have hsplit :
          w367760 W ((k + 1 + 1) • P) - ((k + 1 + 1 : ℕ) : L) ^ 2 * w367760 W P =
          (w367760 W ((k + 1 + 1) • P) + w367760 W (k • P) -
            2 * (w367760 W ((k + 1) • P) + w367760 W P)) -
          (w367760 W (k • P) - (k : L) ^ 2 * w367760 W P) +
          2 * (w367760 W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * w367760 W P) := by
        push_cast
        ring
      rw [hsplit]
      refine w297446 hf (w854814 hf hE hk) ?_
      rw [map_mul]
      calc f 2 * f (w367760 W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * w367760 W P) ≤
            1 * (ρ ^ 4 * e ^ 3) := by
            gcongr
            exact w252599 hf 2
        _ = ρ ^ 4 * e ^ 3 := one_mul _
  exact (pair n).1

end w476159

section w877358

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private noncomputable def w635287 : AbsoluteValue L ℝ :=
  w.adicAbv (show (1 : ℝ≥0) < 2 by norm_num)

private lemma w712273 : IsNonarchimedean (w635287 w) :=
  w.isNonarchimedean_adicAbv _

private lemma v660855 (a b : L) :
    w.valuation L a ≤ w.valuation L b ↔ w635287 w a ≤ w635287 w b := by
  change _ ↔ (w.adicAbvDef _ a : ℝ) ≤ (w.adicAbvDef _ b : ℝ)
  rw [NNReal.coe_le_coe, HeightOneSpectrum.adicAbvDef, HeightOneSpectrum.adicAbvDef]
  exact ((WithZeroMulInt.toNNReal_strictMono (show (1 : ℝ≥0) < 2 by norm_num)).le_iff_le).symm

private lemma w893101 {a : L} (ha : w.valuation L a = 1) : w635287 w a = 1 := by
  apply le_antisymm
  · rw [← map_one (w635287 w), ← v660855, ha, map_one]
  · rw [← map_one (w635287 w), ← v660855, ha, map_one]

end w877358

theorem w788038 : w358920 := by
  intro L _ _ W w p x y h hΔ hp w258551 h4 hpP
  classical
  set f := w635287 w with w388461
  have hf : IsNonarchimedean f := w712273 w
  have key := v660855 w
  have w727411 : f (2 * 3 * p) = 1 := by
    have := w893101 w w258551
    rwa [show (6 : L) = 2 * 3 by norm_num] at this
  rw [map_mul, map_mul] at w727411
  have w126279 := w252599 hf (f := f) 2
  have w144314 := w252599 hf (f := f) 3
  have w618899 := w150343 hf (f := f) p
  have w739633 := AbsoluteValue.nonneg f (2 : L)
  have w687945 := AbsoluteValue.nonneg f (3 : L)
  have hp0 := AbsoluteValue.nonneg f (p : L)
  have h2 : f 2 = 1 := by nlinarith [mul_le_mul w144314 w618899 hp0 zero_le_one]
  have h3 : f 3 = 1 := by nlinarith [mul_le_mul w126279 w618899 hp0 zero_le_one]
  have hpf : f p = 1 := by nlinarith [mul_le_mul w126279 w144314 w687945 zero_le_one]
  have w853198 : 0 < f W.Δ := AbsoluteValue.pos _ hΔ
  set ρ := f W.Δ ^ ((12 : ℕ) : ℝ)⁻¹ with w782590
  have hρ : 0 < ρ := Real.rpow_pos_of_pos w853198 _
  have w660273 : ρ ^ 12 = f W.Δ := Real.rpow_inv_natCast_pow w853198.le (by norm_num)
  have w148024 : f W.c₄ ≤ ρ ^ 4 := by
    have w110434 := (key _ _).1 h4
    rw [map_pow, ← w660273] at w110434
    exact le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) (by
      rw [← pow_mul]; exact w110434)
  have w833170 : f W.c₆ ≤ ρ ^ 6 := by
    have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    have hle : f (W.c₆ ^ 2) ≤ ρ ^ 12 := by
      rw [hrel]
      refine w854814 hf ?_ ?_
      · rw [map_pow]
        calc f W.c₄ ^ 3 ≤ (ρ ^ 4) ^ 3 := by gcongr
          _ = ρ ^ 12 := by ring
      · rw [map_mul, w660273]
        calc f 1728 * f W.Δ ≤ 1 * f W.Δ := by gcongr; exact w252599 hf 1728
          _ = f W.Δ := one_mul _
    rw [map_pow] at hle
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (by
      rw [← pow_mul]; exact hle)
  have hX : f (12 * x + W.b₂) ≤ ρ ^ 2 := by
    by_contra hlt
    rw [not_le] at hlt
    have w769764 : w987397 W (Affine.Point.some x y h) = 12 * x + W.b₂ := by
      simp [w987397]
    have w966046 : 12 * x + W.b₂ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hlt
      have : 0 < ρ ^ 2 := by positivity
      linarith
    have hinv : w367760 W (Affine.Point.some x y h) = (12 * x + W.b₂)⁻¹ := by
      simp [w367760, w769764]
    have hPs : ρ ^ 2 * f (w367760 W (Affine.Point.some x y h)) < 1 := by
      rw [hinv, map_inv₀, ← div_eq_mul_inv, div_lt_one (AbsoluteValue.pos _ w966046)]
      exact hlt
    obtain ⟨-, hbound⟩ := w015803 hf hρ w148024 w833170 (w769764 ▸ w966046) hPs p
    rw [hpP, hinv] at hbound
    have w579418 : w367760 W (0 : W.toAffine.Point) = 0 := by simp [w367760]
    rw [w579418, zero_sub, map_neg_eq_map, map_mul, map_pow, hpf, one_pow, one_mul] at hbound
    have he : 0 < f (12 * x + W.b₂)⁻¹ := AbsoluteValue.pos _ (inv_ne_zero w966046)
    have w740289 : ρ ^ 2 * f (12 * x + W.b₂)⁻¹ < 1 := hinv ▸ hPs
    have : ρ ^ 4 * f (12 * x + W.b₂)⁻¹ ^ 3 < f (12 * x + W.b₂)⁻¹ := by
      calc ρ ^ 4 * f (12 * x + W.b₂)⁻¹ ^ 3 =
            f (12 * x + W.b₂)⁻¹ * (ρ ^ 2 * f (12 * x + W.b₂)⁻¹) ^ 2 := by ring
        _ < f (12 * x + W.b₂)⁻¹ * 1 := by
          gcongr
          exact pow_lt_one₀ (by positivity) w740289 (by norm_num)
        _ = f (12 * x + W.b₂)⁻¹ := mul_one _
    linarith
  have w966046 := AbsoluteValue.nonneg f (12 * x + W.b₂)
  refine ⟨?_, ?_⟩
  · rw [key, map_pow, ← w660273]
    calc f (12 * x + W.b₂) ^ 6 ≤ (ρ ^ 2) ^ 6 := by gcongr
      _ = ρ ^ 12 := by ring
  · have heq := (W.toAffine.equation_iff x y).mp h.1
    have hY : (432 : L) * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
        (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
      simp only [c₄, c₆, b₂, b₄, b₆]
      linear_combination 1728 * heq
    have w178798 : f 432 = 1 := by
      rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
      norm_num
    have w594193 : f (2 * y + W.a₁ * x + W.a₃) ^ 2 ≤ ρ ^ 6 := by
      have := congrArg f hY
      rw [map_mul, w178798, one_mul, map_pow] at this
      rw [this]
      refine w854814 hf (w854814 hf ?_ ?_) ?_
      · rw [map_pow]
        calc f (12 * x + W.b₂) ^ 3 ≤ (ρ ^ 2) ^ 3 := by gcongr
          _ = ρ ^ 6 := by ring
      · rw [map_mul, map_mul]
        calc f 3 * f W.c₄ * f (12 * x + W.b₂) ≤ 1 * ρ ^ 4 * ρ ^ 2 := by
              gcongr
          _ = ρ ^ 6 := by ring
      · rw [map_mul]
        calc f 2 * f W.c₆ ≤ 1 * ρ ^ 6 := by gcongr
          _ = ρ ^ 6 := one_mul _
    rw [key, map_pow, ← w660273]
    calc f (2 * y + W.a₁ * x + W.a₃) ^ 4 = (f (2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2 := by ring
      _ ≤ (ρ ^ 6) ^ 2 := by gcongr
      _ = ρ ^ 12 := by ring

end w387988
