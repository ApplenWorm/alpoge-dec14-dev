import P.M83255

noncomputable section
namespace w439130.F
open NumberField Module w439130.v896959 MvPolynomial
open w357961.w560388.w574028 (ex)

namespace w842366
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : w842366 F r)

theorem w717757 : (R.M₁ : 𝓞 F) = (R.w537118 : 𝓞 F) ^ r * (R.w582664 : 𝓞 F) ^ r * R.w173738 * R.nb * R.w597550 := by
  simp only [M₁]; push_cast; ring

theorem w209737 : (R.μ : 𝓞 F) = (R.M₀ : 𝓞 F) * R.M₁ := by
  simp only [μ]; push_cast; ring

theorem w500368 : R.α ^ r * (R.U * R.a₁) = (R.M₁ : 𝓞 F) * R.a := by
  have w986238 : (R.w173738 : 𝓞 F) * R.a = R.U * R.a₂ := R.w986238
  have hz : R.ζ ^ r * R.α ^ r = (R.w537118 : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  rw [w717757]; simp only [a₁]
  linear_combination (R.U * (R.w582664 : 𝓞 F) ^ r * R.nb * R.w597550 * R.a₂) * hz -
    ((R.w537118 : 𝓞 F) ^ r * (R.w582664 : 𝓞 F) ^ r * R.nb * R.w597550) * w986238

theorem w044747 : R.β ^ r * (R.V * R.b₁) = (R.M₁ : 𝓞 F) * (R.c - R.a) := by
  have w779527 : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.w779527
  have hx : R.ξ ^ r * R.β ^ r = (R.w582664 : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  rw [w717757]; simp only [b₁]
  linear_combination (R.V * (R.w537118 : 𝓞 F) ^ r * R.w173738 * R.w597550 * R.b₂) * hx -
    ((R.w537118 : 𝓞 F) ^ r * (R.w582664 : 𝓞 F) ^ r * R.w173738 * R.w597550) * w779527

theorem w730600 : R.W * R.c₁ = (R.M₁ : 𝓞 F) * R.c := by
  have w382967 : (R.w597550 : 𝓞 F) * R.c = R.W * R.c₂ := R.w382967
  rw [w717757]; simp only [c₁]
  linear_combination -((R.w537118 : 𝓞 F) ^ r * (R.w582664 : 𝓞 F) ^ r * R.w173738 * R.nb) * w382967

end w842366

section
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : w842366 F r)

theorem w438091 : w153449 R v574918.v599770 = R.α := rfl
theorem w469808 : w153449 R v574918.v641011 = R.β := rfl
theorem w421451 : w153449 R v574918.v604374 = (R.μ : 𝓞 F) * R.U * R.a₁ := rfl
theorem w096452 : w153449 R v574918.w277002 = (R.μ : 𝓞 F) * R.V * R.b₁ := rfl
theorem w457751 : w153449 R v574918.a = (R.μ : 𝓞 F) * R.M₁ * R.a := rfl
theorem w257310 : w153449 R v574918.b = (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a) := rfl
theorem w594286 : w153449 R v574918.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
theorem w999615 : w153449 R v574918.m = (R.μ : 𝓞 F) ^ 2 := rfl
theorem w835243 : w153449 R v574918.s = R.t₀ := rfl
theorem w088174 : w153449 R v574918.t = R.s₀ + R.t₀ := rfl
theorem w592159 : w153449 R v574918.v034202 = R.φ := rfl
theorem w842328 : w153449 R (v574918.q 0) = R.t' * R.c₁ := rfl
theorem w951052 : w153449 R (v574918.q 1) = R.s' * R.c₁ := rfl
theorem w730131 : w153449 R (v574918.q 2) = R.t' * R.a₁ - R.s' * R.b₁ := rfl

theorem w380090 : aeval (w153449 R) (w857491 r 0) = R.U := by
  simp only [w857491, map_prod, map_pow, aeval_X]; rfl
theorem w557552 : aeval (w153449 R) (w857491 r 1) = R.V := by
  simp only [w857491, map_prod, map_pow, aeval_X]; rfl
theorem w280560 : aeval (w153449 R) (w857491 r 2) = R.W := by
  simp only [w857491, map_prod, map_pow, aeval_X]; rfl
theorem w215669 : aeval (w153449 R) (w464261 r) = R.φ := by
  simp only [w464261, Fin.prod_univ_three, map_mul, map_prod, map_pow, aeval_X]; rfl

theorem w313040 : aeval (w153449 R) (rel r 0) = 0 := by
  have e : rel r 0 = X v574918.v604374 - w857491 r 0 * (w857491 r 2 * X (v574918.q 1) + X v574918.v641011 ^ r * w857491 r 1 * X (v574918.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, w380090, w557552, w280560, w421451, w951052,
    w730131, w469808, w842366.s', w842366.t']
  linear_combination (R.U * R.a₁) * R.w209737 - (R.U * R.a₁ * (R.M₁ : 𝓞 F)) * R.w717726 -
    (R.U * ((R.s₀ + R.t₀) * R.a₁)) * R.w730600 + (R.U * ((R.s₀ + R.t₀) * R.a₁) - R.U * R.t₀ * R.a₁) * R.w044747

theorem w877067 : aeval (w153449 R) (rel r 1) = 0 := by
  have e : rel r 1 = X v574918.w277002 - w857491 r 1 * (w857491 r 2 * X (v574918.q 0) - X v574918.v599770 ^ r * w857491 r 0 * X (v574918.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, w380090, w557552, w280560, w096452, w842328,
    w730131, w438091, w842366.s', w842366.t']
  linear_combination (R.V * R.b₁) * R.w209737 - (R.V * R.b₁ * (R.M₁ : 𝓞 F)) * R.w717726 -
    (R.V * R.t₀ * R.b₁) * R.w730600 + (R.V * R.t₀ * R.b₁ - R.V * (R.s₀ + R.t₀) * R.b₁) * R.w500368

theorem w920086 : aeval (w153449 R) (rel r 2) = 0 := by
  have e : rel r 2 = X v574918.a - X v574918.v599770 ^ r * X v574918.v604374 := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, w457751, w438091, w421451]
  linear_combination (-(R.μ : 𝓞 F)) * R.w500368

theorem w771035 : aeval (w153449 R) (rel r 3) = 0 := by
  have e : rel r 3 = X v574918.b - X v574918.v641011 ^ r * X v574918.w277002 := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, w257310, w469808, w096452]
  linear_combination (-(R.μ : 𝓞 F)) * R.w044747

theorem w890299 : aeval (w153449 R) (rel r 4) = 0 := by
  have e : rel r 4 = X v574918.c - (X v574918.a + X v574918.b) := rfl
  rw [e]
  simp only [map_sub, map_add, aeval_X, w457751, w257310, w594286]
  ring

theorem w362563 : aeval (w153449 R) (rel r 5) = 0 := by
  have e : rel r 5 = X v574918.m - (X v574918.s * X v574918.b + X v574918.t * X v574918.a) := rfl
  rw [e]
  simp only [map_sub, map_add, map_mul, aeval_X, w999615, w835243, w088174, w457751, w257310]
  linear_combination (R.μ : 𝓞 F) * R.w209737 - ((R.μ : 𝓞 F) * R.M₁) * R.w717726

theorem w658234 : aeval (w153449 R) (rel r 6) = 0 := by
  have e : rel r 6 = X v574918.v034202 - w464261 r := rfl
  rw [e]
  simp only [map_sub, aeval_X, w592159, w215669, sub_self]

end

theorem w169983 : w796095 := by
  intro F _ _ r R i
  fin_cases i
  exacts [w313040 R, w877067 R, w920086 R, w771035 R, w890299 R, w362563 R, w658234 R]

end w439130.F
