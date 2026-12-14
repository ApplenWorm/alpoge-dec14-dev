import P.M85888

noncomputable section
namespace w439130.F
open NumberField Module w439130.v896959 MvPolynomial
open w357961.w560388.w574028 (ex)

structure w842366 (F : Type) [Field F] [NumberField F] (r : ℕ) where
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

namespace w842366
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : w842366 F r)
def M₁ : ℤ := R.w537118 ^ r * R.w582664 ^ r * R.w173738 * R.nb * R.w597550
def μ : ℤ := R.M₀ * R.M₁
def U : 𝓞 F := ∏ j, R.w026888 j ^ ex r j
def V : 𝓞 F := ∏ j, R.ub j ^ ex r j
def W : 𝓞 F := ∏ j, R.w916319 j ^ ex r j
def a₁ : 𝓞 F := R.ζ ^ r * (R.w582664 : 𝓞 F) ^ r * R.nb * R.w597550 * R.a₂
def b₁ : 𝓞 F := R.ξ ^ r * (R.w537118 : 𝓞 F) ^ r * R.w173738 * R.w597550 * R.b₂
def c₁ : 𝓞 F := (R.w537118 : 𝓞 F) ^ r * (R.w582664 : 𝓞 F) ^ r * R.w173738 * R.nb * R.c₂
def s' : 𝓞 F := (R.s₀ + R.t₀) * R.a₁
def t' : 𝓞 F := R.t₀ * R.b₁
def φ : 𝓞 F := (∏ j, R.w026888 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.w916319 j ^ (ex r j - 1))
end w842366

def w153449 {F : Type} [Field F] [NumberField F] {r : ℕ} (R : w842366 F r) : v574918 r → 𝓞 F
  | Sum.inl i => ![R.α, R.β, (R.μ : 𝓞 F) * R.U * R.a₁, (R.μ : 𝓞 F) * R.V * R.b₁,
      (R.μ : 𝓞 F) * R.M₁ * R.a, (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a), (R.μ : 𝓞 F) * R.M₁ * R.c,
      (R.μ : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.φ] i
  | Sum.inr (Sum.inl i) => ![R.t' * R.c₁, R.s' * R.c₁, R.t' * R.a₁ - R.s' * R.b₁] i
  | Sum.inr (Sum.inr vj) => ![R.w026888, R.ub, R.w916319] vj.1 vj.2

def w333144 {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * w627752 F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → w168457 (∏ j, u j ^ k j) ≤ w168457 y + (r : ℝ) ^ 4 * w627752 F) ∧
    (1 - 2 / (r : ℝ)) * w370835 y - w538677 (Ideal.span {y}) ≤ w370835 (∏ j, u j ^ (ex r j - 1))

def w788144 {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * w627752 F ∧ w168457 (y * ζ ^ r) ≤ w370835 y / finrank ℚ F + r * w627752 F ∧
    w168457 α ≤ w168457 y / r + finrank ℚ F * w627752 F

structure w413286 {F : Type} [Field F] [NumberField F] {r : ℕ} (R : w842366 F r) (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  w910061 : w168457 R.c ≤ w351061.ht X + w627752 F
  w925231 : w168457 R.a ≤ w351061.ht X + w627752 F + (3 * finrank ℚ F + 1)
  w128421 : w168457 (R.c - R.a) ≤ w351061.ht X + w627752 F + (3 * finrank ℚ F + 1) + 1
  w597550 : finrank ℚ F * (w351061.ht X - (3 * finrank ℚ F + 1)) ≤ w370835 R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * w627752 F
  w570589 : w538677 (Ideal.span {R.a}) + w538677 (Ideal.span {R.c - R.a}) + w538677 (Ideal.span {R.c}) ≤
    finrank ℚ F * w351061.w647290 X + 3 * (finrank ℚ F * w627752 F)
  w537118 : w333144 r R.w026888 R.w173738 R.a
  w582664 : w333144 r R.ub R.nb (R.c - R.a)
  sc : w333144 r R.w916319 R.w597550 R.c
  w507729 : w788144 r R.ζ R.α R.w537118 R.a
  w527512 : w788144 r R.ξ R.β R.w582664 (R.c - R.a)
  w859674 : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) + w859182 (finrank ℚ F) * w627752 F
  w163472 : w168457 R.s₀ ≤ finrank ℚ F * w168457 R.c + w859182 (finrank ℚ F) * w627752 F

def w321777 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ X : F, X ≠ 0 → X ≠ 1 →
  (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) → ∃ R : w842366 F r, w413286 R X

def w796095 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (R : w842366 F r) (i : Fin 7),
  aeval (w153449 R) (rel r i) = 0

def w556720 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : w842366 F r),
  w413286 R X → δ * w351061.ht X - (7 * finrank ℚ F + 5) ≤ w351061.ht X - w351061.w647290 X →
  (w288696 (finrank ℚ F) r : ℝ) * w627752 F ≤ w351061.ht X →
  w406886 (finrank ℚ F) r δ (w351061.ht X) (w288696 (finrank ℚ F) r * w627752 F) (w153449 R)

def w370919 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (X : F) (R : w842366 F r),
  w413286 R X → (w288696 (finrank ℚ F) r : ℝ) * w627752 F ≤ w351061.ht X →
  (∀ x, w168457 (w153449 R x) ≤ 10 * finrank ℚ F * w351061.ht X) ∧
  (∀ x ∈ ({v574918.v604374, v574918.w277002, v574918.a, v574918.b, v574918.c} : Set (v574918 r)), w168457 (w153449 R x) ≤ w351061.ht X + w288696 (finrank ℚ F) r * w627752 F) ∧
  (w168457 (w153449 R v574918.v599770) ≤ w351061.ht X / r + w288696 (finrank ℚ F) r * w627752 F ∧
    w168457 (w153449 R v574918.v641011) ≤ w351061.ht X / r + w288696 (finrank ℚ F) r * w627752 F) ∧
  w168457 (w153449 R v574918.m) ≤ w288696 (finrank ℚ F) r * w627752 F

def w147572 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : w842366 F r),
  w413286 R X → δ * w351061.ht X - (7 * finrank ℚ F + 5) ≤ w351061.ht X - w351061.w647290 X →
  (w288696 (finrank ℚ F) r : ℝ) * w627752 F ≤ w351061.ht X →
  w153449 R v574918.c ≠ 0 ∧ w153449 R v574918.m ≠ 0 ∧
  finrank ℚ F * (w351061.ht X - w288696 (finrank ℚ F) r * w627752 F) ≤ v023688 (Algebra.norm ℤ (w153449 R v574918.c)) ∧
  finrank ℚ F * (w168457 (w153449 R v574918.v604374) + w168457 (w153449 R v574918.w277002) + w351061.ht X * (δ - 6 / r) - w288696 (finrank ℚ F) r * w627752 F) ≤
    v023688 (Algebra.norm ℤ (w153449 R v574918.v034202)) ∧
  v023688 (Algebra.norm ℤ (w153449 R v574918.v034202)) ≤ 10 * finrank ℚ F * w351061.ht X

def w139076 : Prop := w253752 → w043987 → v265048 → w396625 → v727225 → w321777
def w420866 : Prop := w287648 → w370919
def w987050 : Prop := w287648 → w147572

end w439130.F
