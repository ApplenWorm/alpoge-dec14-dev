module
public import P.M31420

@[expose] public section

namespace w387988
namespace w514659
open IsDedekindDomain NumberField WeierstrassCurve Module
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

private lemma w696373 {K : Type} [Field K] {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v)
    {a b : K} (h : v b < v a) : v (a + b) = v a := by
  apply le_antisymm
  · exact (w573381 a b).trans (max_le le_rfl h.le)
  · by_contra! h'
    have : v a ≤ max (v (a + b)) (v (-b)) := by simpa using w573381 (a + b) (-b)
    rw [AbsoluteValue.map_neg] at this
    exact absurd this (not_le.mpr (max_lt h' h))

private lemma w989927 {K : Type} [Field K] {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v)
    (n : ℕ) : v n ≤ 1 :=
  w573381.apply_natCast_le_one (by simp) (by simp)

section Node

variable {K : Type} [Field K]

private noncomputable def w023169 (j : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, -36 / (j - 1728), -1 / (j - 1728)⟩

private lemma w198972 (j : K) : (w023169 j).b₂ = 1 := by
  simp [w023169, WeierstrassCurve.b₂]

private lemma w978151 (j : K) : (w023169 j).b₄ = -72 / (j - 1728) := by
  simp [w023169, WeierstrassCurve.b₄]; ring

private lemma w762164 (j : K) : (w023169 j).b₆ = -4 / (j - 1728) := by
  simp [w023169, WeierstrassCurve.b₆]; ring

private lemma w617193 (j : K) (hD : j - 1728 ≠ 0) :
    (w023169 j).b₈ = -(j - 1728 + 1296) / (j - 1728) ^ 2 := by
  simp [w023169, WeierstrassCurve.b₈]; field_simp; ring

private lemma w371316 (j : K) (hD : j - 1728 ≠ 0) : (w023169 j).c₄ = j / (j - 1728) := by
  simp [w023169, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; field_simp; ring

private lemma w650515 (j : K) (hD : j - 1728 ≠ 0) : (w023169 j).c₆ = -j / (j - 1728) := by
  simp [w023169, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]; field_simp; ring

private lemma w461933 (j : K) (hD : j - 1728 ≠ 0) : (w023169 j).Δ = j ^ 2 / (j - 1728) ^ 3 := by
  simp [w023169, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; field_simp; ring

private lemma w626786 (j : K) (hj : j ≠ 0) (hD : j - 1728 ≠ 0) : (w023169 j).c₄ ^ 3 / (w023169 j).Δ = j := by
  rw [w371316 j hD, w461933 j hD]; field_simp

private lemma w997816 (u a b : K) (hu : u ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    u⁻¹ ^ 4 * a * b / (u⁻¹ ^ 6 * b * a) = u ^ 2 := by
  field_simp

private lemma w059994 [CharZero K] (u b r : K) (hu : u ≠ 0) :
    (u ^ 2 * (u⁻¹ ^ 2 * (b + 12 * r)) - b) / 12 = r := by
  field_simp; ring

end Node

private lemma w123590 (W : WeierstrassCurve F) [(W.baseChange (AlgebraicClosure F)).IsElliptic] :
    (W.baseChange (AlgebraicClosure F)).j = algebraMap F _ (W.c₄ ^ 3 / W.Δ) := by
  simp only [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, map_div₀, map_pow]
  ring

theorem w144128 (w170526 : w954536) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (w573381 : IsNonarchimedean v) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : 1 < v (algebraMap F (AlgebraicClosure F) (w420111 W))) :
    ∃ (w492572 : WeierstrassCurve F) (w780697 r : F), w492572.Δ ≠ 0 ∧ w780697 ≠ 0 ∧
      w689465 v (w492572.baseChange (AlgebraicClosure F)) ∧
      v (algebraMap F (AlgebraicClosure F) w492572.Δ) * v (algebraMap F (AlgebraicClosure F) (w420111 W)) = 1 ∧
      ∃ e : w316265 w492572 ≃+ w316265 W, ∀ P, P ≠ 0 →
        (e P).xRep 0 = algebraMap F _ w780697 * P.xRep 0 + algebraMap F _ r := by
  set K := AlgebraicClosure F
  set j := w420111 W with w882727
  set φ := algebraMap F K with hφ
  set x := v (φ j) with hx
  have hx0 : 0 < x := by linarith
  have hj0 : j ≠ 0 := by intro h; rw [hx, h, map_zero, map_zero] at hj; linarith
  have w740289 : ∀ n : ℕ, v (φ n) < x := fun n => by
    rw [map_natCast]; exact (w989927 w573381 n).trans_lt hj
  have hD : v (φ (j - 1728)) = x := by
    rw [map_sub, sub_eq_add_neg]
    refine w696373 w573381 ?_
    rw [AbsoluteValue.map_neg]; simpa using w740289 1728
  have hD0 : j - 1728 ≠ 0 := by intro h; rw [h, map_zero, map_zero] at hD; linarith
  have hD' : v (φ (j - 1728 + 1296)) = x := by
    rw [map_add, ← hD]
    refine w696373 w573381 ?_
    rw [hD]; simpa using w740289 1296
  set w492572 := w023169 j with w547309
  have w647932 : w492572.Δ ≠ 0 := by rw [w547309, w461933 j hD0]; exact div_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ hD0)
  have w052579 : v (φ w492572.b₈) = x⁻¹ := by
    rw [w547309, w617193 j hD0, map_div₀, map_neg, map_pow, map_div₀, AbsoluteValue.map_neg,
      map_pow, hD', hD]; field_simp
  have w604278 : v (φ w492572.b₄) ≤ x⁻¹ := by
    rw [w547309, w978151 j, map_div₀, map_div₀, hD, div_eq_mul_inv]
    have : v (φ (-72)) ≤ 1 := by
      rw [map_neg, AbsoluteValue.map_neg, hφ, map_ofNat]; simpa using w989927 w573381 72
    nlinarith [inv_pos.mpr hx0]
  have w535042 : v (φ w492572.b₆) ≤ x⁻¹ := by
    rw [w547309, w762164 j, map_div₀, map_div₀, hD, div_eq_mul_inv]
    have : v (φ (-4)) ≤ 1 := by
      rw [map_neg, AbsoluteValue.map_neg, hφ, map_ofNat]; simpa using w989927 w573381 4
    nlinarith [inv_pos.mpr hx0]
  have w925635 : w689465 v (w492572.baseChange K) := by
    simp only [w689465, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈]
    refine ⟨by rw [w547309, w198972, map_one, AbsoluteValue.map_one], by rw [w052579]; exact w604278,
      by rw [w052579]; exact w535042, by rw [w052579]; exact inv_lt_one_of_one_lt₀ hj, ?_⟩
    intro h; rw [h, AbsoluteValue.map_zero] at w052579; exact (inv_pos.mpr hx0).ne' w052579.symm
  have w684780 : v (φ w492572.Δ) * x = 1 := by
    rw [w547309, w461933 j hD0, map_div₀, map_pow, map_pow, map_div₀, map_pow,
      map_pow, hD]; field_simp; rfl
  set E := W.baseChange K with hE
  set E' := w492572.baseChange K with w745764
  have w610815 : E.IsElliptic := ⟨by
    rw [hE, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr hΔ)⟩
  have w803367 : E'.IsElliptic := ⟨by
    rw [w745764, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr w647932)⟩
  have w610183 : E.j = E'.j := by
    rw [@w123590 F _ _ W w610815, @w123590 F _ _ w492572 w803367, w547309, w626786 j hj0 hD0]; rfl
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq E E' w610183
  have w148024 : φ w492572.c₄ = (C.u⁻¹ : Kˣ) ^ 4 * φ W.c₄ := by
    have := congrArg WeierstrassCurve.c₄ hC
    rw [WeierstrassCurve.variableChange_c₄] at this
    simpa [hE, w745764, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄] using this.symm
  have w833170 : φ w492572.c₆ = (C.u⁻¹ : Kˣ) ^ 6 * φ W.c₆ := by
    have := congrArg WeierstrassCurve.c₆ hC
    rw [WeierstrassCurve.variableChange_c₆] at this
    simpa [hE, w745764, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆] using this.symm
  have hb2 : φ w492572.b₂ = (C.u⁻¹ : Kˣ) ^ 2 * (φ W.b₂ + 12 * C.r) := by
    have := congrArg WeierstrassCurve.b₂ hC
    rw [WeierstrassCurve.variableChange_b₂] at this
    simpa [hE, w745764, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂] using this.symm
  have w148312 : W.c₄ ≠ 0 := by
    intro h; apply hj0; rw [w882727, w420111, h]; simp
  have w740140 : w492572.c₆ ≠ 0 := by
    rw [w547309, w650515 j hD0]; exact div_ne_zero (neg_ne_zero.mpr hj0) hD0
  have hu0 : (C.u : K) ≠ 0 := C.u.ne_zero
  set w780697 := w492572.c₄ * W.c₆ / (w492572.c₆ * W.c₄) with hu2
  have w899955 : φ W.c₆ ≠ 0 := by
    intro h; apply (map_ne_zero φ).mpr w740140; rw [w833170, h, mul_zero]
  have w831074 : φ w780697 = (C.u : K) ^ 2 := by
    rw [hu2, map_div₀, map_mul, map_mul, w148024, w833170]
    have : φ W.c₄ ≠ 0 := (map_ne_zero φ).mpr w148312
    simp only [Units.val_inv_eq_inv_val]
    exact w997816 _ _ _ hu0 this w899955
  set r := (w780697 * w492572.b₂ - W.b₂) / 12 with hr
  have w290478 : φ r = C.r := by
    rw [hr, map_div₀, map_sub, map_mul, w831074, hb2]
    simp only [Units.val_inv_eq_inv_val]
    rw [map_ofNat]
    exact w059994 _ _ _ hu0
  have w687431 : w780697 ≠ 0 := by
    intro h; apply pow_ne_zero 2 hu0; rw [← w831074, h, map_zero]
  refine ⟨w492572, w780697, r, w647932, w687431, w925635, by rw [hx] at w684780; exact w684780, ?_⟩
  have h := w170526 K E C
  rw [hC] at h
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun P hP => ?_⟩
  rw [he P hP, w831074, w290478]

end w514659
end w387988
