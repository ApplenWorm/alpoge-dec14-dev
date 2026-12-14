module
public import P.M47790

@[expose] public section

namespace w387988

open w387988.w007212 WeierstrassCurve

section w713473

variable {p : ℕ} [Fact p.Prime]

def w432404 (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]) : Prop :=
  ‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧ ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1

theorem w156266 (W : WeierstrassCurve ℤ_[p]) {x y : ℚ_[p]}
    (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y) :
    Affine.Point.some x y h ∈ w311478 W ↔ ¬ w432404 W x y := by
  refine ⟨fun hP => hP x y h rfl, fun hP x' y' h' w214820 => ?_⟩
  obtain ⟨rfl, rfl⟩ := Affine.Point.some.inj w214820
  exact hP

theorem w863802 (W : WeierstrassCurve ℤ_[p]) : 0 ∈ w311478 W :=
  fun _ _ _ h => nomatch h

def w138715 (W : WeierstrassCurve ℤ_[p]) (x y : ℤ_[p]) : Prop :=
  W.toAffine.Equation x y ∧ (p : ℤ_[p]) ∣ x ∧ (p : ℤ_[p]) ∣ y

theorem w217583 : w138715 (⟨0, 0, 0, p, 0⟩ : WeierstrassCurve ℤ_[p]) 0 0 :=
  ⟨by simp [Affine.equation_iff], dvd_zero _, dvd_zero _⟩

def w253652 (W : WeierstrassCurve ℤ_[p]) (A : Set ℤ_[p]) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : ℤ_[p], w138715 W x₁ y₁ → w138715 W x₂ y₂ → x₁ ∈ A → x₂ ∈ A →
    ∃ k : ℕ, (p : ℤ_[p]) ^ k ∣ y₁ + y₂ + W.a₁ * x₁ + W.a₃ ∧
      ¬ (p : ℤ_[p]) ^ (k + 1) ∣
        x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂

def w357816 (W : WeierstrassCurve ℤ_[p]) (B : Set ℤ_[p]) : Prop :=
  ∃ k : ℕ, ∀ x y : ℤ_[p], w138715 W x y → x ∈ B →
    (p : ℤ_[p]) ^ k ∣ x ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ 2 * y + W.a₁ * x + W.a₃

def w759846 (W : WeierstrassCurve ℤ_[p]) (m : ℕ) : Prop :=
  ∃ S T : List (Set ℤ_[p]), (∀ A ∈ S, w253652 W A) ∧ (∀ B ∈ T, w357816 W B) ∧
    (∀ x y : ℤ_[p], w138715 W x y → (∃ A ∈ S, x ∈ A) ∨ ∃ B ∈ T, x ∈ B) ∧
    S.length + 2 * T.length ≤ m

def w334407 (W : WeierstrassCurve ℤ_[p]) : Prop :=
  IsUnit W.b₂ ∧ W.b₈ ∣ W.b₄ ∧ W.b₈ ∣ W.b₆ ∧ (p : ℤ_[p]) ∣ W.b₈ ∧ W.b₈ ≠ 0

theorem w931108 : w334407 (⟨1, 0, 0, 0, p⟩ : WeierstrassCurve ℤ_[p]) := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp [w334407, b₂, b₄, b₆, b₈, hp]

end w713473

def w538455 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (H : AddSubgroup G) (S T : List (Set G)),
    (∀ A ∈ S, ∀ x ∈ A, ∀ y ∈ A, x - y ∈ H) → (∀ B ∈ T, ∀ x ∈ B, ∀ y ∈ B, x - y ∈ H ∨ x + y ∈ H) →
    (∀ g : G, g ∈ H ∨ (∃ A ∈ S, g ∈ A) ∨ ∃ B ∈ T, g ∈ B) →
    1 ≤ H.index ∧ H.index ≤ 1 + S.length + 2 * T.length

def w122489 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (y c : ℤ_[p]) (k : ℕ), (p : ℤ_[p]) ^ (k + 1) ∣ c →
    (p : ℤ_[p]) ^ (2 * k + 1) ∣ y * (y + c) → (p : ℤ_[p]) ^ (k + 1) ∣ y

def w754216 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x₀ y₀ x y : ℚ_[p]),
    (W.baseChange ℚ_[p]).toAffine.Equation x₀ y₀ → (W.baseChange ℚ_[p]).toAffine.Equation x y →
    w432404 W x₀ y₀ → ‖x - x₀‖ < 1 → w432404 W x y

open Classical in
def w348915 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (P Q : (W.baseChange ℚ_[p]).toAffine.Point),
    P ∉ w311478 W → Q ∈ w311478 W → P + Q ∉ w311478 W

def w648822 : Prop := w754216 → w348915

def w468765 : Prop := w348915 → w140895

def w636956 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (x y X Y : ℚ_[p]), X = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * x + C.r →
    Y = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 3 * y + ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * C.s * x + C.t →
    (((C • W).baseChange ℚ_[p]).toAffine.Equation x y ↔
      (W.baseChange ℚ_[p]).toAffine.Equation X Y) ∧
    (w432404 (C • W) x y ↔ w432404 W X Y)

def w553260 : Prop :=
  w954536 → w754216 → w636956 → w118949

def w987362 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), ¬ (p : ℤ_[p]) ∣ W.Δ → w111975 W = 1

def w591680 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : w594332), w727919 W κ →
    (∀ n, κ ≠ .w316087 n) → ∃ C : VariableChange ℤ_[p],
      w022120 (C • W) 1 1 1 1 1 ∧ w727919 (C • W) κ

def w359625 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]),
    w022120 W 1 1 1 1 1 → (W.baseChange ℚ_[p]).toAffine.Equation x y →
    w432404 W x y → ‖x‖ < 1 ∧ ‖y‖ < 1

def w922298 : Prop := w359625 → w214965

def w231714 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (m : ℕ),
    w022120 W 1 1 1 1 1 → w759846 W m →
    1 ≤ w111975 W ∧ w111975 W ≤ m + 1

def w853056 : Prop := w538455 → w359625 → w214965 → w231714

def w350436 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), w022120 W 1 1 1 1 1 →
    (w727919 W .w795114 → w759846 W 0) ∧ (w727919 W .w832021 → w759846 W 1) ∧
      (w727919 W .w312668 → w759846 W 2)

def w229678 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    (w727919 W .w164508 → w759846 W 2) ∧
      (w727919 W .w254273 → w759846 W 1) ∧
      (w727919 W .w977806 → w759846 W 0)

def w904368 : Prop := w122489 → w229678

def w843641 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    w727919 W (.w401001 0) → w759846 W 3

def w162623 : Prop := w122489 → w843641

def w425299 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → w213565 W n →
    ∀ x y : ℤ_[p], w138715 W x y → (p : ℤ_[p]) ^ 2 ∣ y ∧
      ((p : ℤ_[p]) ^ 2 ∣ x + W.a₂ ∨ (p : ℤ_[p]) ^ ((n + 3) / 2) ∣ x)

def w369474 : Prop := w122489 → w425299

def w033485 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → w213565 W n →
    w253652 W {x | (p : ℤ_[p]) ^ 2 ∣ x + W.a₂}

def w001156 : Prop := w425299 → w033485

def w130842 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), Odd n →
    w727919 W (.w401001 n) → w759846 W 3

def w775828 : Prop := w425299 → w033485 → w130842

def w399880 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), Even n → 1 ≤ n →
    w727919 W (.w401001 n) → w759846 W 3

def w632202 : Prop := w122489 → w425299 → w033485 → w399880

def w147843 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 → (p : ℤ_[p]) ∣ W.Δ →
    ¬ (p : ℤ_[p]) ∣ W.c₄ → ∃ C : VariableChange ℤ_[p],
      w334407 (C • W) ∧ Associated (C • W).b₈ W.Δ

def w477561 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]), w334407 W →
    (W.baseChange ℚ_[p]).toAffine.Equation x y → w432404 W x y → ‖x‖ < 1

def w078091 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]), w334407 W →
    Odd W.b₈.valuation → (W.baseChange ℚ_[p]).toAffine.Equation x y → ‖W.b₈‖ < ‖x‖ ^ 2

def w071355 : Prop := w122489 → w078091

open Classical in
def w991572 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (P Q : (W.baseChange ℚ_[p]).toAffine.Point), w334407 W →
    (‖P.xRep 0‖ = ‖Q.xRep 0‖ → P - Q ∈ w311478 W ∨ P + Q ∈ w311478 W) ∧
      (‖P.xRep 0‖ ^ 2 ≤ ‖W.b₈‖ → ‖Q.xRep 0‖ ^ 2 ≤ ‖W.b₈‖ → P - Q ∈ w311478 W)

def w493824 : Prop := w419614 → w477561 → w991572

def w565852 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), w334407 W →
    1 ≤ w111975 W ∧ w111975 W ≤ W.b₈.valuation

def w966323 : Prop := w538455 → w477561 → w078091 → w991572 → w565852

def w038033 : Prop := w283458 (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℤ) = 5

def w829095 : Prop := w140895 → w026289 → w038033

end w387988
