module

public import P.M05031
public import P.M89997

@[expose] public section

namespace w387988

open PowerSeries WeierstrassCurve
open scoped Classical
open w327140

section Family

variable {K : Type} [Field K] [CharZero K]

private structure w922212 (W : WeierstrassCurve (LaurentSeries K))
    (W₀ : WeierstrassCurve K) : Prop where
  short : W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0
  w273663 : W₀.a₁ = 0 ∧ W₀.a₂ = 0 ∧ W₀.a₃ = 0
  w741280 : w487342 W.a₄ W₀.a₄
  w948503 : w487342 W.a₆ W₀.a₆
  separable : ∀ x : K, x ^ 3 + W₀.a₄ * x + W₀.a₆ = 0 → 3 * x ^ 2 + W₀.a₄ ≠ 0

variable {W : WeierstrassCurve (LaurentSeries K)} {W₀ : WeierstrassCurve K}

private lemma w695449 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) {x y : R} (hxy : V.toAffine.Equation x y) :
    y ^ 2 = x ^ 3 + V.a₄ * x + V.a₆ := by
  have := (Affine.equation_iff x y).1 hxy
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, h2, h3] at this
  linear_combination this

omit [CharZero K] in
private lemma w922212.v894655 (hg : w922212 W W₀) {x y : LaurentSeries K}
    {a b : K} (h : W.toAffine.Equation x y) (hx : w487342 x a) (hy : w487342 y b) :
    b ^ 2 = a ^ 3 + W₀.a₄ * a + W₀.a₆ :=
  (hy.pow 2).v633342 (by
    rw [w695449 hg.short h]
    exact ((hx.pow 3).add (hg.w741280.mul hx)).add hg.w948503)

private lemma w922212.v393088 (hg : w922212 W W₀) {x y : LaurentSeries K}
    {a b : K} (h : W.toAffine.Equation x y) (hx : w487342 x a) (hy : w487342 y b) :
    W₀.toAffine.Nonsingular a b := by
  have e₀ := hg.v894655 h hx hy
  obtain ⟨h1, h2, h3⟩ := hg.w273663
  rw [Affine.nonsingular_iff']
  refine ⟨(Affine.equation_iff a b).2 (by rw [h1, h2, h3]; linear_combination e₀), ?_⟩
  rw [h1, h2, h3]
  by_cases hb : b = 0
  · left
    have hs := hg.separable a (by rw [hb] at e₀; linear_combination -e₀)
    intro h0
    apply hs
    linear_combination -h0
  · right
    intro h0
    apply hb
    have h2b : (2 : K) * b = 0 := by linear_combination h0
    simpa using h2b

omit [CharZero K] in
private lemma w922212.w077833 (hg : w922212 W W₀) {x y : LaurentSeries K}
    (h : W.toAffine.Equation x y) (hx : w441913 0 x) : w441913 0 y := by
  by_contra hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (by simp [w441913])
  obtain ⟨o, ho⟩ := w930402 hy0
  have hrhs : w441913 0 (y ^ 2) := by
    rw [w695449 hg.short h]
    have hxr := w068257 hx
    exact (((hxr.pow 3).add (hg.w741280.mul hxr)).add hg.w948503).w193002
  unfold w441913 at hy hrhs
  rw [ho, not_le, WithTop.coe_lt_coe] at hy
  rw [sq, HahnSeries.orderTop_mul, ho, ← WithTop.coe_add, WithTop.coe_le_coe] at hrhs
  omega

private noncomputable def w242930 (hg : w922212 W W₀) :
    W.toAffine.Point → W₀.toAffine.Point
  | .zero => 0
  | .some x y h =>
    if hx : w441913 0 x then
      .some (x.coeff 0) (y.coeff 0) (hg.v393088 h.1 (w068257 hx)
        (w068257 (hg.w077833 h.1 hx)))
    else 0

private lemma w305011 (hg : w922212 W W₀) {x y : LaurentSeries K} {a b : K}
    (h : W.toAffine.Nonsingular x y) (h₀ : W₀.toAffine.Nonsingular a b) (hx : w487342 x a)
    (hy : w487342 y b) : w242930 hg (.some x y h) = .some a b h₀ := by
  obtain rfl := hx.coeff
  obtain rfl := hy.coeff
  simp only [w242930, hx.w193002, ↓reduceDIte]

private lemma w876355 (hg : w922212 W W₀) {x y : LaurentSeries K}
    (h : W.toAffine.Nonsingular x y) (hx : ¬ w441913 0 x) :
    w242930 hg (.some x y h) = 0 := by
  simp only [w242930, hx, ↓reduceDIte]

private lemma w598940 (hg : w922212 W W₀)
    {x₁ y₁ x₂ y₂ : LaurentSeries K} {a₁ b₁ a₂ b₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (h₁₀ : W₀.toAffine.Nonsingular a₁ b₁)
    (w379992 : W₀.toAffine.Nonsingular a₂ b₂) (w075239 : w487342 x₁ a₁) (w082005 : w487342 y₁ b₁)
    (w768954 : w487342 x₂ a₂) (w007602 : w487342 y₂ b₂) :
    w242930 hg (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = .some a₁ b₁ h₁₀ + .some a₂ b₂ w379992 := by
  have e₁ := w695449 hg.short h₁.1
  have e₂ := w695449 hg.short h₂.1
  have w475674 := hg.v894655 h₁.1 w075239 w082005
  have w981650 := hg.v894655 h₂.1 w768954 w007602
  have r2 : w487342 (2 : LaurentSeries K) 2 := by simpa using w938178 (K := K) 2
  have w080042 : w487342 (3 : LaurentSeries K) 3 := by simpa using w938178 (K := K) 3
  by_cases H₀ : a₁ = a₂ ∧ b₁ = -b₂
  · rw [Affine.Point.add_of_Y_eq H₀.1 (by rw [w996557 hg.w273663]; exact H₀.2)]
    by_cases H : x₁ = x₂ ∧ y₁ = -y₂
    · rw [Affine.Point.add_of_Y_eq H.1 (by rw [w996557 hg.short]; exact H.2)]
      rfl
    rw [Affine.Point.add_some (by rwa [w996557 hg.short])]
    apply w876355
    rw [w059251 hg.short, sub_sub]
    obtain ⟨n, d, c, hs, w057762, hc, w293067, hd⟩ : ∃ (n d : LaurentSeries K) (c : K),
        W.toAffine.slope x₁ x₂ y₁ y₂ = n / d ∧ w487342 n c ∧ c ≠ 0 ∧ w487342 d 0 ∧
          d ≠ 0 := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ -y₂ := fun hy => H ⟨hx, hy⟩
        have w315725 : y₁ = y₂ := by
          have hm : (y₁ - y₂) * (y₁ + y₂) = 0 := by
            rw [hx] at e₁
            linear_combination e₁ - e₂
          rcases mul_eq_zero.1 hm with h | h
          · exact sub_eq_zero.1 h
          · exact absurd (eq_neg_of_add_eq_zero_left h) hy
        have w917417 : b₁ = b₂ := w082005.v633342 (by rw [w315725]; exact w007602)
        have hb : b₁ = 0 := by
          have h2b : (2 : K) * b₁ = 0 := by linear_combination w917417 + H₀.2
          simpa using h2b
        refine ⟨3 * x₁ ^ 2 + W.a₄, 2 * y₁, 3 * a₁ ^ 2 + W₀.a₄, w409566 hg.short hx hy,
          (w080042.mul (w075239.pow 2)).add hg.w741280,
          hg.separable a₁ (by rw [hb] at w475674; linear_combination -w475674),
          by simpa [hb] using r2.mul w082005, ?_⟩
        intro h0
        have hy0 : y₁ = 0 := (mul_eq_zero.1 h0).resolve_left (r2.v915263 two_ne_zero)
        exact hy (by rw [← w315725, hy0]; simp)
      · have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
        have w293067 : w487342 (x₁ - x₂) 0 := by simpa [H₀.1] using w075239.v121055 w768954
        rw [Affine.slope_of_X_ne hx]
        by_cases hb : b₁ = 0
        · have hb₂ : b₂ = 0 := by
            have h' := H₀.2
            rw [hb] at h'
            linear_combination h'
          have w807948 : w487342 (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) (3 * a₁ ^ 2 + W₀.a₄) := by
            have h' := (((w075239.pow 2).add (w075239.mul w768954)).add (w768954.pow 2)).add hg.w741280
            rw [← H₀.1] at h'
            convert h' using 1
            ring
          have hc := hg.separable a₁ (by rw [hb] at w475674; linear_combination -w475674)
          have hD : y₁ + y₂ ≠ 0 := by
            intro h0
            have hm : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) = 0 := by
              linear_combination e₂ - e₁ + (y₁ - y₂) * h0
            rcases mul_eq_zero.1 hm with h | h
            · exact hd h
            · exact hc (w807948.v633342 (by rw [h]; exact w525603))
          refine ⟨x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄, y₁ + y₂, _, ?_, w807948, hc,
            by simpa [hb, hb₂] using w082005.add w007602, hD⟩
          rw [div_eq_div_iff hd hD]
          linear_combination e₁ - e₂
        · refine ⟨y₁ - y₂, x₁ - x₂, b₁ - b₂, rfl, w082005.v121055 w007602, ?_, w293067, hd⟩
          intro h
          apply hb
          linear_combination (h + H₀.2) / 2
    rw [hs]
    exact w044874 w057762 hc w293067 hd (w075239.add w768954)
  · have w408659 : ¬(a₁ = a₂ ∧ b₁ = W₀.toAffine.negY a₂ b₂) := by rwa [w996557 hg.w273663]
    have H : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
      rw [w996557 hg.short]
      rintro ⟨hx, hy⟩
      exact H₀ ⟨w075239.v633342 (by rw [hx]; exact w768954), w082005.v633342 (by rw [hy]; exact w007602.v480196)⟩
    rw [Affine.Point.add_some H, Affine.Point.add_some w408659]
    have w398963 : w487342 (W.toAffine.slope x₁ x₂ y₁ y₂) (W₀.toAffine.slope a₁ a₂ b₁ b₂) := by
      by_cases ha : a₁ = a₂
      · have hb : b₁ ≠ -b₂ := fun hb => H₀ ⟨ha, hb⟩
        have w917417 : b₁ = b₂ := by
          have hm : (b₁ - b₂) * (b₁ + b₂) = 0 := by
            rw [ha] at w475674
            linear_combination w475674 - w981650
          rcases mul_eq_zero.1 hm with h | h
          · exact sub_eq_zero.1 h
          · exact absurd (eq_neg_of_add_eq_zero_left h) hb
        have w055743 : (2 : K) * b₁ ≠ 0 := by
          intro h
          apply hb
          have hb' : b₁ = 0 := by simpa using h
          rw [← w917417, hb', neg_zero]
        rw [w409566 hg.w273663 ha hb]
        by_cases hx : x₁ = x₂
        · have hy : y₁ ≠ -y₂ := fun hy => hb (w082005.v633342 (by rw [hy]; exact w007602.v480196))
          rw [w409566 hg.short hx hy]
          exact ((w080042.mul (w075239.pow 2)).add hg.w741280).v964276 (r2.mul w082005) w055743
        · have hD : w487342 (y₁ + y₂) (2 * b₁) := by
            have h' := w082005.add w007602
            rw [← w917417] at h'
            convert h' using 1
            ring
          have hD0 : y₁ + y₂ ≠ 0 := hD.v915263 w055743
          have hN : (y₁ - y₂) / (x₁ - x₂) = (x₁ ^ 2 + x₁ * x₂ +    x₂ ^ 2 + W.a₄) / (y₁ + y₂) := by
            rw [div_eq_div_iff (sub_ne_zero.2 hx) hD0]
            linear_combination e₁ - e₂
          rw [Affine.slope_of_X_ne hx, hN]
          have w807948 : w487342 (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) (3 * a₁ ^ 2 + W₀.a₄) := by
            have h' := (((w075239.pow 2).add (w075239.mul w768954)).add (w768954.pow 2)).add hg.w741280
            rw [← ha] at h'
            convert h' using 1
            ring
          exact w807948.v964276 hD w055743
      · have hx : x₁ ≠ x₂ := fun hx => ha (w075239.v633342 (by rw [hx]; exact w768954))
        rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne ha]
        exact (w082005.v121055 w007602).v964276 (w075239.v121055 w768954) (sub_ne_zero.2 ha)
    apply w305011
    · rw [w059251 hg.short, w059251 hg.w273663]
      exact ((w398963.pow 2).v121055 w075239).v121055 w768954
    · rw [w145093 hg.short, w145093 hg.w273663]
      exact ((w398963.mul ((((w398963.pow 2).v121055 w075239).v121055 w768954).v121055 w075239)).add w082005).v480196

private lemma w162862 (hg : w922212 W W₀)
    {x₁ y₁ x₂ y₂ : LaurentSeries K} {a₂ b₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (w379992 : W₀.toAffine.Nonsingular a₂ b₂)
    (hx₁ : ¬ w441913 0 x₁) (w768954 : w487342 x₂ a₂) (w007602 : w487342 y₂ b₂) :
    w242930 hg (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = .some a₂ b₂ w379992 := by
  have e₁ := w695449 hg.short h₁.1
  have r2 : w487342 (2 : LaurentSeries K) 2 := by simpa using w938178 (K := K) 2
  have w080042 : w487342 (3 : LaurentSeries K) 3 := by simpa using w938178 (K := K) 3
  have hx0 : x₁ ≠ 0 := by
    rintro rfl
    exact hx₁ (by simp [w441913])
  obtain ⟨o, ho⟩ := w930402 hx0
  have w116903 : o < 0 := by
    unfold w441913 at hx₁
    rw [ho, not_le] at hx₁
    exact_mod_cast hx₁
  have w199935 : w441913 o x₁ := ho.ge
  have w476606 : w441913 o x₂ := w768954.w193002.mono w116903.le
  have dA := hg.w741280.w193002
  have w187344 := hg.w948503.w193002
  have w702232 := w007602.w193002
  have d2 := r2.w193002
  have d3 := w080042.w193002
  obtain ⟨q, hq, w884245⟩ : ∃ q : ℤ, y₁.orderTop = q ∧ 2 * q = 3 * o := by
    have w220781 : w441913 o (W.a₄ * x₁ + W.a₆) :=
      ((dA.mul w199935).mono (by omega)).add (w187344.mono w116903.le)
    have w570746 : (x₁ ^ 3).orderTop = ((3 * o : ℤ) : WithTop ℤ) := by
      rw [pow_succ, sq, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, ho,
        ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
      ring
    have hsq : (y₁ ^ 2).orderTop = ((3 * o : ℤ) : WithTop ℤ) := by
      rw [e₁, add_assoc]
      refine w588544 ((show w441913 (3 * o) (x₁ ^ 3) from w570746.ge).add
        (w220781.mono (by omega))) ?_
      rw [HahnSeries.coeff_add, w220781.v821012 (by omega), add_zero]
      exact HahnSeries.coeff_orderTop_ne w570746
    have hy0 : y₁ ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, HahnSeries.orderTop_zero] at hsq
      exact WithTop.top_ne_coe hsq
    obtain ⟨q, hq⟩ := w930402 hy0
    refine ⟨q, hq, ?_⟩
    rw [sq, HahnSeries.orderTop_mul, hq, ← WithTop.coe_add, WithTop.coe_inj] at hsq
    omega
  have w190203 : q < o := by omega
  have w565229 : w441913 q y₁ := hq.ge
  have hx : x₁ ≠ x₂ := by
    intro h
    rw [h] at hx₁
    exact hx₁ w768954.w193002
  have hD : (x₁ - x₂).orderTop = (o : WithTop ℤ) := by
    refine w588544 (w199935.v121055 w476606) ?_
    rw [HahnSeries.coeff_sub, w768954.w193002.v821012 w116903, sub_zero]
    exact HahnSeries.coeff_orderTop_ne ho
  obtain ⟨i, w687288⟩ : ∃ i, i = (x₁ - x₂)⁻¹ := ⟨_, rfl⟩
  have w845117 : w441913 (-o) i := by
    rw [w687288]
    exact (w767460 hD).ge
  have hi : (x₁ - x₂) * i = 1 := by
    rw [w687288]
    exact mul_inv_cancel₀ (sub_ne_zero.2 hx)
  rw [Affine.Point.add_of_X_ne hx]
  apply w305011
  · rw [Affine.slope_of_X_ne hx, w059251 hg.short, div_eq_mul_inv, ← w687288]
    have hx3 : ((y₁ - y₂) * i) ^ 2 - x₁ - x₂ = x₂ + (W.a₄ * x₁ + W.a₆ - 2 * y₁ * y₂ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) * i * i := by
      linear_combination i ^ 2 * e₁ + (x₁ + 2 * x₂) * ((x₁ - x₂) * i + 1) * hi
    rw [hx3]
    have w069117 : w441913 q (W.a₄ * x₁ + W.a₆ - 2 * y₁ * y₂ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) :=
      (((((dA.mul w199935).mono (by omega)).add (w187344.mono (by omega))).v121055
        (((d2.mul w565229).mul w702232).mono (by omega))).add ((w007602.pow 2).w193002.mono
          (by omega))).add (((d3.mul w199935).mul (w768954.pow 2).w193002).mono (by omega))
        |>.v121055 ((r2.mul (w768954.pow 3)).w193002.mono (by omega))
    simpa only [add_zero] using
      w768954.add (w154421 (((w069117.mul w845117).mul w845117).mono (by omega)))
  · rw [Affine.slope_of_X_ne hx, w145093 hg.short, div_eq_mul_inv, ← w687288]
    have w722886 : -((y₁ - y₂) * i * (((y₁ - y₂) * i) ^ 2 - x₁ - x₂ - x₁) + y₁) =
        y₂ + 2 * y₂ * ((W.a₄ * x₁ + W.a₆ + 3 * x₁ * x₁ * x₂ - 3 * x₁ * x₂ ^ 2 + x₂ ^ 3) *
          (i * i * i)) - ((y₁ - y₂) * (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 + 3 * x₁ * x₂ ^ 2 -
            2 * x₂ ^ 3) + 2 * y₂ ^ 2 * y₁) * (i * i * i) := by
      linear_combination (2 * y₂ * i ^ 3 - (y₁ - y₂) * i * i ^ 2) * e₁ +
        ((y₁ - y₂) + 2 * y₂ * ((x₁ - x₂) ^ 2 * i ^ 2 + (x₁ - x₂) * i + 1) -
          (y₁ - y₂) * i * (x₁ + 2 * x₂) * ((x₁ - x₂) * i + 1)) * hi
    rw [w722886]
    have w517411 : w441913 (-o + -o + -o) (i * i * i) := (w845117.mul w845117).mul w845117
    have w750049 : w441913 (2 * o) (W.a₄ * x₁ + W.a₆ + 3 * x₁ * x₁ * x₂ - 3 * x₁ * x₂ ^ 2 +
        x₂ ^ 3) :=
      (((((dA.mul w199935).mono (by omega)).add (w187344.mono (by omega))).add
        ((((d3.mul w199935).mul w199935).mul w768954.w193002).mono (by omega))).v121055
          (((d3.mul w199935).mul (w768954.pow 2).w193002).mono (by omega))).add
        ((w768954.pow 3).w193002.mono (by omega))
    have w214359 : w441913 o (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 + 3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) :=
      (((((dA.mul w199935).mono (by omega)).add (w187344.mono (by omega))).add
        ((w007602.pow 2).w193002.mono (by omega))).add
          (((d3.mul w199935).mul (w768954.pow 2).w193002).mono (by omega))).v121055
        ((r2.mul (w768954.pow 3)).w193002.mono (by omega))
    have w277076 : w441913 (q + o) ((y₁ - y₂) * (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) + 2 * y₂ ^ 2 * y₁) :=
      ((w565229.v121055 (w702232.mono (by omega))).mul w214359).add
        (((d2.mul (w007602.pow 2).w193002).mul w565229).mono (by omega))
    have r₁ := w154421 ((w750049.mul w517411).mono (by omega))
    have r₂ := w154421 ((w277076.mul w517411).mono (by omega))
    simpa only [mul_zero, add_zero, sub_zero] using (w007602.add ((r2.mul w007602).mul r₁)).v121055 r₂

private lemma w230662 (hg : w922212 W W₀) (P : W.toAffine.Point)
    {x₂ y₂ : LaurentSeries K} {a₂ b₂ : K} (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (w768954 : w487342 x₂ a₂) (w007602 : w487342 y₂ b₂) :
    w242930 hg (P + .some x₂ y₂ h₂) = w242930 hg P + w242930 hg (.some x₂ y₂ h₂) := by
  have w379992 := hg.v393088 h₂.1 w768954 w007602
  rw [w305011 hg h₂ w379992 w768954 w007602]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change w242930 hg (0 + .some x₂ y₂ h₂) = 0 + _
    rw [zero_add, zero_add]
    exact w305011 hg h₂ w379992 w768954 w007602
  · by_cases hx : w441913 0 x₁
    · have w075239 := w068257 hx
      have w082005 := w068257 (hg.w077833 h₁.1 hx)
      have h₁₀ := hg.v393088 h₁.1 w075239 w082005
      rw [w305011 hg h₁ h₁₀ w075239 w082005]
      exact w598940 hg h₁ h₂ h₁₀ w379992 w075239 w082005 w768954 w007602
    · rw [w876355 hg h₁ hx, zero_add]
      exact w162862 hg h₁ h₂ w379992 hx w768954 w007602

private lemma w139158 (j₀ : ℤ) :
    w922212 (w529820 K j₀) (w362772 j₀ (0 : K)) := by
  have w162929 : w487342 (HahnSeries.single 1 1 : LaurentSeries K) 0 :=
    ⟨X, HahnSeries.ofPowerSeries_X, constantCoeff_X⟩
  have w437752 : w487342 (-27 : LaurentSeries K) (-27) := by
    simpa using (w938178 (K := K) 27).v480196
  have w590419 : w487342 (-54 : LaurentSeries K) (-54) := by
    simpa using (w938178 (K := K) 54).v480196
  by_cases h : j₀ = 1728
  · refine ⟨by simp [w529820, w362772, h], by simp [w362772, h], ?_, ?_, ?_⟩ <;>
      simp only [w529820, w362772, h, ↓reduceIte]
    · exact w437752
    · exact w590419.mul w162929
    · intro x h1 h2
      have hx2 : x ^ 2 = 9 := by linear_combination h2 / 3
      have w643135 : x * 18 = 0 := by linear_combination -h1 + x * hx2
      have hx0 : x = 0 := by simpa using w643135
      rw [hx0] at hx2
      norm_num at hx2
  · refine ⟨by simp [w529820, w362772, h], by simp [w362772, h], ?_, ?_, ?_⟩ <;>
      simp only [w529820, w362772, h, ↓reduceIte]
    · exact w437752.mul w162929
    · exact w590419
    · intro x h1 h2
      have hx2 : x ^ 2 = 0 := by linear_combination h2 / 3
      have hx0 : x = 0 := by simpa using hx2
      rw [hx0] at h1
      norm_num at h1

end Family

theorem w347656 : w387516 := by
  intro K _ _ j₀ p T x₁ hp w729210 hT hx
  have := Fact.mk hp
  have hg := w139158 (K := K) j₀
  rcases T with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, addOrderOf_zero] at hT
    exact absurd hT hp.one_lt.ne
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
  have w949345 : w487342 x (constantCoeff x₁) := ⟨x₁, hx.symm, rfl⟩
  have ry := w068257 (hg.w077833 h.1 w949345.w193002)
  have hmul : ∀ k : ℕ, w242930 hg (k • Affine.Point.some x y h) =
      k • w242930 hg (Affine.Point.some x y h) := by
    intro k
    induction k with
    | zero => rw [zero_nsmul, zero_nsmul]; rfl
    | succ k ih => rw [succ_nsmul, succ_nsmul, w230662 hg _ h w949345 ry, ih]
  have hpT : p • w242930 hg (Affine.Point.some x y h) = 0 := by
    rw [← hmul, ← hT, addOrderOf_nsmul_eq_zero]
    rfl
  have w713276 : w242930 hg (Affine.Point.some x y h) ≠ 0 := by
    rw [w305011 hg h (hg.v393088 h.1 w949345 ry) w949345 ry]
    exact Affine.Point.some_ne_zero _
  have w472461 : addOrderOf (w242930 hg (Affine.Point.some x y h)) = p :=
    addOrderOf_eq_prime hpT w713276
  refine ⟨w242930 hg (.some x y h), w472461, fun k w532320 hkp => ?_⟩
  have hk : k • w242930 hg (.some x y h) ≠ 0 := by
    intro h0
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [w472461] at hdvd
    exact absurd (Nat.le_of_dvd w532320 hdvd) (not_le.2 hkp)
  rw [← hmul] at hk ⊢
  generalize hQ : k • Affine.Point.some x y h = Q at hk ⊢
  rcases Q with _ | ⟨u, v, huv⟩
  · exact absurd rfl hk
  by_cases hu : w441913 0 u
  · obtain ⟨F, hF, hF0⟩ := w068257 hu
    have w484899 := w068257 hu
    have w830936 := w068257 (hg.w077833 huv.1 hu)
    refine ⟨F, by simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]; exact hF.symm, ?_⟩
    rw [w305011 hg huv (hg.v393088 huv.1 w484899 w830936) w484899 w830936]
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    exact hF0
  · exact absurd (w876355 hg huv hu) hk

end w387988
