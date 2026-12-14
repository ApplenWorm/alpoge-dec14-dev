import Mathlib
import P.M28223
import P.M62824
import P.M11158
import P.M13907
import P.M20746

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w733392.C.w409227

open w733392 w733392.F Polynomial WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem w405141 (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem w106103 (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem w851911 (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem w344058 (fr : Frame W) : fr.s ≠ 0 := fun h0 => w405141 fr (by rw [← fr.sq, h0]; ring)

theorem w450141 (fr : Frame W) : fr.v407895 = fr.s ^ 2 := by rw [Frame.v407895, fr.sq]

theorem w419555 (fr : Frame W) : fr.e 1 = fr.e 0 + fr.s ^ 2 := by linear_combination -fr.sq

theorem w183489 (fr : Frame W) : fr.lam = (fr.e 2 - fr.e 0) / fr.s ^ 2 := by rw [Frame.lam, fr.sq]

theorem w580075 (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (w106103 fr) (w405141 fr)

theorem w539179 (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  rw [Frame.lam, div_eq_one_iff_eq (w405141 fr)] at h
  exact w851911 fr (by linear_combination h)

theorem w892347 (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + φ W.b₂ * fr.e i ^ 2 + 2 * φ W.b₄ * fr.e i + φ W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at this
  exact this

theorem w670423 (fr : Frame W) :
    φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 ∧
      φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 ∧
        φ W.a₆ = -(fr.e 0 * fr.e 1 * fr.e 2) - φ W.a₃ ^ 2 / 4 := by
  have w575353 := w892347 fr 0
  have r1 := w892347 fr 1
  have r2 := w892347 fr 2
  have w754179 := w405141 fr
  have w739633 := w106103 fr
  have h21 := w851911 fr
  have w627721 : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 1 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ w754179 (by linear_combination r1 - w575353)
  have w165832 : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 2 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ w739633 (by linear_combination r2 - w575353)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + φ W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination w165832 - w627721)
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have w604278 : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have w535042 : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  rw [hb2, w604278, w535042] at w575353
  rw [hb2, w604278] at w627721
  rw [hb2] at q
  have v2 : φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 := by linear_combination q / 4
  have w490815 : φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 := by
    rw [v2] at w627721; linear_combination w627721 / 4
  refine ⟨v2, w490815, ?_⟩
  rw [v2, w490815] at w575353
  linear_combination w575353 / 4

local notation "w702044" => AlgebraicClosure K

theorem w159126 : (W.toAffine⁄w702044).a₁ = φ W.a₁ := rfl
theorem w332547 : (W.toAffine⁄w702044).a₂ = φ W.a₂ := rfl
theorem w804682 : (W.toAffine⁄w702044).a₃ = φ W.a₃ := rfl
theorem w883007 : (W.toAffine⁄w702044).a₄ = φ W.a₄ := rfl
theorem w332680 : (W.toAffine⁄w702044).a₆ = φ W.a₆ := rfl

theorem w389624 (l : w702044) : (w651222 l).toAffine.a₁ = 0 := rfl
theorem w682012 (l : w702044) : (w651222 l).toAffine.a₂ = -(1 + l) := rfl
theorem w116987 (l : w702044) : (w651222 l).toAffine.a₃ = 0 := rfl
theorem w621824 (l : w702044) : (w651222 l).toAffine.a₄ = l := rfl
theorem w371606 (l : w702044) : (w651222 l).toAffine.a₆ = 0 := rfl

theorem w593412 (l : w702044) : (w651222 l).toAffine.Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [w651222, v150566, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem w820316 (fr : Frame W) : (w651222 fr.lam).toAffine.Δ ≠ 0 := by
  rw [w593412]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (w580075 fr)))
    (pow_ne_zero 2 (sub_ne_zero.2 (w539179 fr)))

theorem w793407 (fr : Frame W) (x y : w702044) :
    (W.toAffine⁄w702044).Equation x y ↔ (w651222 fr.lam).toAffine.Equation (fr.X x) (fr.Y x y) := by
  obtain ⟨h2, h4, w911673⟩ := w670423 fr
  have hs := w344058 fr
  have I : (y ^ 2 + φ W.a₁ * x * y + φ W.a₃ * y) - (x ^ 3 + φ W.a₂ * x ^ 2 + φ W.a₄ * x + φ W.a₆) =
      fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 + fr.lam * fr.X x)) := by
    simp only [Frame.X, Frame.Y, w450141, w183489]
    rw [h2, h4, w911673, w419555]
    field_simp
    ring
  rw [equation_iff, equation_iff, w159126, w332547, w804682, w883007, w332680, w389624, w682012, w116987, w621824, w371606]
  constructor
  · intro h
    have h0 : fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 +
        fr.lam * fr.X x)) = 0 := by rw [← I]; linear_combination h
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd h0 (pow_ne_zero 6 hs)
    · linear_combination h0
  · intro h
    linear_combination I + fr.s ^ 6 * h

theorem w992142 [W.IsElliptic] : (W.toAffine⁄w702044).Δ ≠ 0 := by
  rw [show (W.toAffine⁄w702044).Δ = φ W.Δ from WeierstrassCurve.map_Δ _ _]
  exact (_root_.map_ne_zero _).2 W.isUnit_Δ.ne_zero

theorem w069713 (fr : Frame W) (x y : w702044) (h : (W.toAffine⁄w702044).Nonsingular x y) :
    (w651222 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) :=
  (equation_iff_nonsingular_of_Δ_ne_zero (w820316 fr)).1 ((w793407 fr x y).1 h.1)

theorem w630431 [W.IsElliptic] (fr : Frame W) (x y : w702044)
    (h : (w651222 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) : (W.toAffine⁄w702044).Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero w992142).1 ((w793407 fr x y).2 h.1)

theorem w976863 (fr : Frame W) (x y : w702044) :
    fr.Y x ((W.toAffine⁄w702044).negY x y) = (w651222 fr.lam).toAffine.negY (fr.X x) (fr.Y x y) := by
  have hs := w344058 fr
  simp only [negY, Frame.Y, w450141, w159126, w804682, w389624, w116987]
  field_simp
  ring

theorem w052968 (fr : Frame W) : Function.Injective fr.X := by
  intro a b h
  simp only [Frame.X, w450141] at h
  exact sub_left_injective ((div_left_inj' (pow_ne_zero 2 (w344058 fr))).1 h)

theorem w871753 (fr : Frame W) (x : w702044) : Function.Injective (fr.Y x) := by
  intro a b h
  simp only [Frame.Y] at h
  have h' := (div_left_inj' (mul_ne_zero (by rw [w450141]; exact pow_ne_zero 2 (w344058 fr)) (w344058 fr))).1 h
  exact add_right_cancel h'

theorem w896879 (fr : Frame W) (x1 w838305 t : w702044) :
    fr.X ((W.toAffine⁄w702044).addX x1 w838305 t) =
      (w651222 fr.lam).toAffine.addX (fr.X x1) (fr.X w838305) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := w670423 fr
  have hs := w344058 fr
  simp only [addX, Frame.X, w450141, w183489, w159126, w332547, w389624, w682012]
  rw [h2, w419555]
  field_simp
  ring

theorem w560180 (fr : Frame W) (x1 w838305 w223984 t : w702044) :
    fr.Y ((W.toAffine⁄w702044).addX x1 w838305 t) ((W.toAffine⁄w702044).addY x1 w838305 w223984 t) =
      (w651222 fr.lam).toAffine.addY (fr.X x1) (fr.X w838305) (fr.Y x1 w223984) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := w670423 fr
  have hs := w344058 fr
  simp only [addY, negAddY, negY, addX, Frame.X, Frame.Y, w450141, w183489, w159126, w332547, w804682, w389624,
    w682012, w116987]
  rw [h2, w419555]
  field_simp
  ring

theorem w726735 (fr : Frame W) (x1 w838305 w223984 y2 : w702044) (h1 : (W.toAffine⁄w702044).Equation x1 w223984)
    (h2 : (W.toAffine⁄w702044).Equation w838305 y2) (hxy : ¬(x1 = w838305 ∧ w223984 = (W.toAffine⁄w702044).negY w838305 y2)) :
    (w651222 fr.lam).toAffine.slope (fr.X x1) (fr.X w838305) (fr.Y x1 w223984) (fr.Y w838305 y2) =
      ((W.toAffine⁄w702044).slope x1 w838305 w223984 y2 + φ W.a₁ / 2) / fr.s := by
  have hs := w344058 fr
  by_cases hx : x1 = w838305
  · have hy : w223984 ≠ (W.toAffine⁄w702044).negY w838305 y2 := fun h => hxy ⟨hx, h⟩
    have w315725 : w223984 = y2 := Y_eq_of_Y_ne h1 h2 hx hy
    subst hx
    subst w315725
    have hY : fr.Y x1 w223984 ≠ (w651222 fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 w223984) := by
      rw [← w976863]
      exact fun h => hy (w871753 fr x1 h)
    rw [slope_of_Y_ne rfl hY, slope_of_Y_ne rfl hy]
    have hL : fr.Y x1 w223984 - (w651222 fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 w223984) =
        (w223984 - (W.toAffine⁄w702044).negY x1 w223984) / fr.s ^ 3 := by
      simp only [negY, Frame.Y, w450141, w159126, w804682, w389624, w116987]
      field_simp
      ring
    have w675665 : w223984 - (W.toAffine⁄w702044).negY x1 w223984 = 2 * w223984 + φ W.a₁ * x1 + φ W.a₃ := by
      simp only [negY, w159126, w804682]
      ring
    have hD : w223984 - (W.toAffine⁄w702044).negY x1 w223984 ≠ 0 := sub_ne_zero.2 hy
    rw [hL]
    generalize w105040 : w223984 - (W.toAffine⁄w702044).negY x1 w223984 = D at hD w675665 ⊢
    obtain ⟨c2, w905775, -⟩ := w670423 fr
    simp only [Frame.X, Frame.Y, w450141, w183489, w159126, w332547, w883007, w389624, w682012, w621824]
    rw [c2, w905775, w419555]
    field_simp
    subst w675665
    ring
  · have hX : fr.X x1 ≠ fr.X w838305 := fun h => hx (w052968 fr h)
    have hd : x1 - w838305 ≠ 0 := sub_ne_zero.2 hx
    rw [slope_of_X_ne hX, slope_of_X_ne hx]
    have w660390 : fr.X x1 - fr.X w838305 = (x1 - w838305) / fr.s ^ 2 := by
      simp only [Frame.X, w450141]
      field_simp
      ring
    have w948063 : fr.Y x1 w223984 - fr.Y w838305 y2 = ((w223984 - y2) + φ W.a₁ * (x1 - w838305) / 2) / fr.s ^ 3 := by
      simp only [Frame.Y, w450141]
      field_simp
      ring
    rw [w660390, w948063]
    generalize x1 - w838305 = u at hd ⊢
    generalize w223984 - y2 = v
    field_simp

open Classical in
theorem w043063 (fr : Frame W) : fr.v749107 = w984794 fr.X fr.Y (w069713 fr) := by
  funext P
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show (if h' : (w651222 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (w651222 fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (w069713 fr x y h)]
    rfl

theorem w918046 (fr : Frame W) (P Q : w300491 W) : fr.v749107 (P + Q) = fr.v749107 P + fr.v749107 Q := by
  rw [w043063]
  exact w349629 fr.X fr.Y (fun t => (t + φ W.a₁ / 2) / fr.s) (w069713 fr) (w976863 fr) (w052968 fr)
    (w871753 fr) (w726735 fr) (w896879 fr) (w560180 fr) P Q

theorem w816597 [W.IsElliptic] (fr : Frame W) : Function.Bijective fr.v749107 := by
  rw [w043063]
  refine ⟨w075566 fr.X fr.Y (w069713 fr) (w052968 fr) (w871753 fr), ?_⟩
  rintro (_ | ⟨u, v, h⟩)
  · exact ⟨0, rfl⟩
  · have hs := w344058 fr
    have hX : fr.X (fr.s ^ 2 * u + fr.e 0) = u := by
      simp only [Frame.X, w450141]
      field_simp
      ring
    have hY : fr.Y (fr.s ^ 2 * u + fr.e 0)
        (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2) = v := by
      simp only [Frame.Y, w450141]
      field_simp
      ring
    have hns : (w651222 fr.lam).toAffine.Nonsingular (fr.X (fr.s ^ 2 * u + fr.e 0))
        (fr.Y (fr.s ^ 2 * u + fr.e 0)
          (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2)) := by
      rw [hX, hY]
      exact h
    refine ⟨.some _ _ (w630431 fr _ _ hns), ?_⟩
    rw [w099644]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩

theorem w975707 (l : w702044) : (w651222 l).c₄ = 16 * (l ^ 2 - l + 1) := by
  simp only [w651222, v150566, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem w303025 (l : w702044) : (w651222 l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [w651222, v150566, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem w514929 (a s l : w702044) (hs : s ≠ 0) (w308160 : l ≠ 0) (w239942 : l - 1 ≠ 0) :
    (16 * ((a + (a + s ^ 2) + (a + l * s ^ 2)) ^ 2 -
        3 * (a * (a + s ^ 2) + a * (a + l * s ^ 2) + (a + s ^ 2) * (a + l * s ^ 2)))) ^ 3 /
      (16 * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2) =
    (16 * (l ^ 2 - l + 1)) ^ 3 / (16 * l ^ 2 * (l - 1) ^ 2) := by
  have e : (a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2)) =
      s ^ 2 * (l * s ^ 2) * ((l - 1) * s ^ 2) := by ring
  have h1 : (16 : w702044) * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2 ≠ 0 := by
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs)
      (mul_ne_zero w308160 (pow_ne_zero 2 hs))) (mul_ne_zero w239942 (pow_ne_zero 2 hs))))
  have h2 : (16 : w702044) * l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 w308160)) (pow_ne_zero 2 w239942)
  rw [div_eq_div_iff h1 h2]
  ring

theorem w826174 [W.IsElliptic] (fr : Frame W) :
    φ W.j = (w651222 fr.lam).c₄ ^ 3 / (w651222 fr.lam).Δ := by
  obtain ⟨h2, h4, w911673⟩ := w670423 fr
  have hs := w344058 fr
  have hj : W.j = W.c₄ ^ 3 / W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
    field_simp
  have w148024 : φ W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 -
      3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, map_add, map_sub,
      map_mul, map_pow, map_ofNat]
    rw [h2, h4]
    ring
  have hD : φ W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    rw [h2, h4, w911673]
    ring
  have w441559 : fr.e 2 = fr.e 0 + fr.lam * fr.s ^ 2 := by
    rw [w183489]
    field_simp
    ring
  have w239942 : fr.lam - 1 ≠ 0 := sub_ne_zero.2 (w539179 fr)
  rw [hj, map_div₀, map_pow, w148024, hD, w419555, w441559, w975707, w303025]
  exact w514929 (fr.e 0) fr.s fr.lam hs (w580075 fr) w239942

theorem w646120 (fr : Frame W) (σ : w702044 ≃ₐ[K] w702044) (hσ : ∀ i, σ (fr.e i) = fr.e i) (P : w300491 W) :
    w972207 (fr.v749107 (w670872 W σ P)) = σ (w972207 (fr.v749107 P)) ∧
      F.w281531 (fr.v749107 (w670872 W σ P)) = σ fr.s / fr.s * σ (F.w281531 (fr.v749107 P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨?_, ?_⟩
    · show (0 : w702044) = σ 0
      rw [map_zero]
    · show (0 : w702044) = σ fr.s / fr.s * σ 0
      rw [map_zero, mul_zero]
  · have hs := w344058 fr
    have w619246 : σ fr.s ≠ 0 := (_root_.map_ne_zero σ).2 hs
    rw [w043063]
    show w972207 (w984794 fr.X fr.Y (w069713 fr) (Point.some _ _ _)) = σ (w972207 (w984794 fr.X fr.Y (w069713 fr) (Point.some x y h))) ∧ _
    rw [w099644, w099644]
    show fr.X (σ x) = σ (fr.X x) ∧ fr.Y (σ x) (σ y) = σ fr.s / fr.s * σ (fr.Y x y)
    refine ⟨?_, ?_⟩
    · simp only [Frame.X, Frame.v407895, map_div₀, map_sub, hσ]
    · simp only [Frame.Y, Frame.v407895, map_div₀, map_sub, map_add, map_mul, hσ, AlgEquiv.commutes,
        map_ofNat]
      field_simp

end w733392.C.w409227

namespace w733392.C

open w733392 w733392.F w733392.C.w409227

theorem w129522 : w733392.C.w750226 := fun _ _ _ _ _ fr => ⟨w580075 fr, w539179 fr⟩

theorem w998465 : w733392.C.w405579 := fun _ _ _ _ _ fr => ⟨w069713 fr, w918046 fr, w816597 fr⟩

theorem w955240 : w733392.C.w125465 := fun _ _ _ _ _ fr σ hσ P => w646120 fr σ hσ P

theorem w722362 : w733392.C.w625369 := fun _ _ _ _ _ fr => w826174 fr

end w733392.C
