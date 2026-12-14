import P.M68960
import P.M95527

section

noncomputable section

namespace w403962.w525494

open _root_.NumberField Module
open w357961.w560388.w574028 (ex)

structure w703012 (F : Type) [Field F] [NumberField F] (r : ℕ) where
  a : 𝓞 F
  c : 𝓞 F
  w026888 : Fin (r ^ 2 + 1) → 𝓞 F
  ub : Fin (r ^ 2 + 1) → 𝓞 F
  w916319 : Fin (r ^ 2 + 1) → 𝓞 F
  w173738 : ℤ
  nb : ℤ
  w597550 : ℤ
  a₂ : 𝓞 F
  b₂ : 𝓞 F
  c₂ : 𝓞 F
  ζ : 𝓞 F
  α : 𝓞 F
  ξ : 𝓞 F
  β : 𝓞 F
  w537118 : ℤ
  w582664 : ℤ
  s₀ : 𝓞 F
  t₀ : 𝓞 F
  M₀ : ℤ
  w986238 : (w173738 : 𝓞 F) * a = (∏ j, w026888 j ^ ex r j) * a₂
  w779527 : (nb : 𝓞 F) * (c - a) = (∏ j, ub j ^ ex r j) * b₂
  w382967 : (w597550 : 𝓞 F) * c = (∏ j, w916319 j ^ ex r j) * c₂
  eα : ζ * α = w537118
  eβ : ξ * β = w582664
  w717726 : s₀ * a + t₀ * c = M₀
  hc : c ≠ 0
  hn : w173738 ≠ 0 ∧ nb ≠ 0 ∧ w597550 ≠ 0 ∧ w537118 ≠ 0 ∧ w582664 ≠ 0 ∧ M₀ ≠ 0

namespace w703012

variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : w703012 F r)

def w341417 : ℤ := R.w537118 ^ r * R.w582664 ^ r * R.w173738 * R.nb * R.w597550

def v563462 : ℤ := R.M₀ * R.w341417

def w498055 : 𝓞 F := ∏ j, R.w026888 j ^ ex r j

def w131230 : 𝓞 F := ∏ j, R.ub j ^ ex r j

def v261386 : 𝓞 F := ∏ j, R.w916319 j ^ ex r j

def w788553 : 𝓞 F := R.ζ ^ r * (R.w582664 : 𝓞 F) ^ r * R.nb * R.w597550 * R.a₂

def w868477 : 𝓞 F := R.ξ ^ r * (R.w537118 : 𝓞 F) ^ r * R.w173738 * R.w597550 * R.b₂

def w615952 : 𝓞 F := (R.w537118 : 𝓞 F) ^ r * (R.w582664 : 𝓞 F) ^ r * R.w173738 * R.nb * R.c₂

def w671695 : 𝓞 F := (R.s₀ + R.t₀) * R.w788553

def w387701 : 𝓞 F := R.t₀ * R.w868477

def w793836 : 𝓞 F :=
  (∏ j, R.w026888 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.w916319 j ^ (ex r j - 1))

private theorem w587299 :
    (R.w341417 : 𝓞 F) = (R.w537118 : 𝓞 F) ^ r * (R.w582664 : 𝓞 F) ^ r * R.w173738 * R.nb * R.w597550 := by
  push_cast [w341417]; ring

private theorem w583884 :
    R.α ^ r * (R.w498055 * R.w788553) = R.w341417 * R.a := by
  have hz : R.ζ ^ r * R.α ^ r = (R.w537118 : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  have w986238 : (R.w173738 : 𝓞 F) * R.a = R.w498055 * R.a₂ := R.w986238
  rw [w587299, w788553]
  linear_combination (R.w498055 * (R.w582664 : 𝓞 F) ^ r * R.nb * R.w597550 * R.a₂) * hz -
    ((R.w537118 : 𝓞 F) ^ r * (R.w582664 : 𝓞 F) ^ r * R.nb * R.w597550) * w986238

private theorem w453082 :
    R.β ^ r * (R.w131230 * R.w868477) = R.w341417 * (R.c - R.a) := by
  have hx : R.ξ ^ r * R.β ^ r = (R.w582664 : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  have w779527 : (R.nb : 𝓞 F) * (R.c - R.a) = R.w131230 * R.b₂ := R.w779527
  rw [w587299, w868477]
  linear_combination (R.w131230 * (R.w537118 : 𝓞 F) ^ r * R.w173738 * R.w597550 * R.b₂) * hx -
    ((R.w537118 : 𝓞 F) ^ r * (R.w582664 : 𝓞 F) ^ r * R.w173738 * R.w597550) * w779527

private theorem w281209 : R.v261386 * R.w615952 = R.w341417 * R.c := by
  have w382967 : (R.w597550 : 𝓞 F) * R.c = R.v261386 * R.c₂ := R.w382967
  rw [w587299, w615952]
  linear_combination -((R.w537118 : 𝓞 F) ^ r * (R.w582664 : 𝓞 F) ^ r * R.w173738 * R.nb) * w382967

end w703012

def w153449 {F : Type} [Field F] [NumberField F] {r : ℕ} (R : w703012 F r) : w439130.v896959.v574918 r → 𝓞
    F
  | Sum.inl i => ![R.α, R.β, (R.v563462 : 𝓞 F) * R.w498055 * R.w788553,
      (R.v563462 : 𝓞 F) * R.w131230 * R.w868477, (R.v563462 : 𝓞 F) * R.w341417 * R.a,
      (R.v563462 : 𝓞 F) * R.w341417 * (R.c - R.a), (R.v563462 : 𝓞 F) * R.w341417 * R.c,
      (R.v563462 : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.w793836] i
  | Sum.inr (Sum.inl i) => ![R.w387701 * R.w615952, R.w671695 * R.w615952,
      R.w387701 * R.w788553 - R.w671695 * R.w868477] i
  | Sum.inr (Sum.inr vj) => ![R.w026888, R.ub, R.w916319] vj.1 vj.2

theorem w443421 {F : Type} [Field F] [NumberField F] {r : ℕ} (R : w703012 F r)
    (i : Fin 7) : MvPolynomial.aeval (w153449 R) (w439130.v896959.rel r i) = 0 := by
  have hμ : (R.v563462 : 𝓞 F) = R.M₀ * R.w341417 := by push_cast [w703012.v563462]; rfl
  have hA := R.w583884
  have hB := R.w453082
  have hC := R.w281209
  have hM : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.w717726
  fin_cases i <;>
    simp [w439130.v896959.rel, w439130.v896959.w857491, w439130.v896959.w464261, w153449, w703012.w793836,
        Fin.prod_univ_three,
      w703012.w671695, w703012.w387701, ← w703012.w498055.eq_1,
      ← w703012.w131230.eq_1, ← w703012.v261386.eq_1]
  · linear_combination (R.w498055 * R.w788553) * hμ - (R.w498055 * R.w788553 * R.w341417) * hM -
      (R.w498055 * ((R.s₀ + R.t₀) * R.w788553)) * hC +
      (R.w498055 * ((R.s₀ + R.t₀) * R.w788553) - R.w498055 * R.t₀ * R.w788553) * hB
  · linear_combination (R.w131230 * R.w868477) * hμ - (R.w131230 * R.w868477 * R.w341417) * hM -
      (R.w131230 * R.t₀ * R.w868477) * hC +
      (R.w131230 * R.t₀ * R.w868477 - R.w131230 * (R.s₀ + R.t₀) * R.w868477) * hA
  · linear_combination -(R.v563462 : 𝓞 F) * hA
  · linear_combination -(R.v563462 : 𝓞 F) * hB
  · ring
  · linear_combination (R.v563462 : 𝓞 F) * hμ - (R.v563462 * R.w341417 : 𝓞 F) * hM

def w333144 {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ)
    (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * w439130.v896959.w627752 F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
      w439130.v896959.w168457 (∏ j, u j ^ k j) ≤ w439130.v896959.w168457 y + (r : ℝ) ^ 4 * w439130.v896959.w627752 F) ∧
    (1 - 2 / (r : ℝ)) * w370835 y - w781594 (Ideal.span {y}) ≤
      w370835 (∏ j, u j ^ (ex r j - 1))

def w788144 {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) :
    Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * w439130.v896959.w627752 F ∧ w439130.v896959.w168457 (y * ζ ^ r) ≤ w370835 y /
      finrank ℚ F + r * w439130.v896959.w627752 F ∧
    w439130.v896959.w168457 α ≤ w439130.v896959.w168457 y / r + finrank ℚ F * w439130.v896959.w627752 F

structure w703012.v798222 {F : Type} [Field F] [NumberField F] {r : ℕ} (R : w703012 F r)
    (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  w910061 : w439130.v896959.w168457 R.c ≤ w351061.ht X + w439130.v896959.w627752 F
  w925231 : w439130.v896959.w168457 R.a ≤ w351061.ht X + w439130.v896959.w627752 F + (3 * finrank ℚ F + 1)
  w128421 : w439130.v896959.w168457 (R.c - R.a) ≤ w351061.ht X + w439130.v896959.w627752 F + (3 * finrank ℚ F + 1) + 1
  w597550 : finrank ℚ F * (w351061.ht X - (3 * finrank ℚ F + 1)) ≤ w370835 R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * w439130.v896959.w627752 F
  w570589 : w781594 (Ideal.span {R.a}) + w781594 (Ideal.span {R.c - R.a}) +
          w781594 (Ideal.span {R.c}) ≤ finrank ℚ F * w351061.w647290 X + 3 * (finrank ℚ F *
              w439130.v896959.w627752 F)
  w537118 : w333144 r R.w026888 R.w173738 R.a
  w582664 : w333144 r R.ub R.nb (R.c - R.a)
  sc : w333144 r R.w916319 R.w597550 R.c
  w507729 : w788144 r R.ζ R.α R.w537118 R.a
  w527512 : w788144 r R.ξ R.β R.w582664 (R.c - R.a)
  w859674 : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) +
          w859182 (finrank ℚ F) * w439130.v896959.w627752 F
  w163472 : w439130.v896959.w168457 R.s₀ ≤ finrank ℚ F * w439130.v896959.w168457 R.c + w859182 (finrank ℚ F) * w439130.v896959.w627752
          F

end w403962.w525494
