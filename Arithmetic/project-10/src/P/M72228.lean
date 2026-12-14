module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

namespace w387988.w007212

open WeierstrassCurve

inductive w594332 where
  | w316087 (n : ℕ)
  | w795114
  | w832021
  | w312668
  | w401001 (n : ℕ)
  | w164508
  | w254273
  | w977806

def w594332.w514445 : w594332 → ℕ
  | w316087 n => max n 1
  | w795114 => 1
  | w832021 => 2
  | w312668 => 3
  | w401001 n => n + 5
  | w164508 => 7
  | w254273 => 8
  | w977806 => 9

variable {p : ℕ} [Fact p.Prime]

def w022120 (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ : ℕ) : Prop :=
  (p : ℤ_[p]) ^ i₁ ∣ W.a₁ ∧ (p : ℤ_[p]) ^ i₂ ∣ W.a₂ ∧ (p : ℤ_[p]) ^ i₃ ∣ W.a₃ ∧
    (p : ℤ_[p]) ^ i₄ ∣ W.a₄ ∧ (p : ℤ_[p]) ^ i₆ ∣ W.a₆

def w233671 (W : WeierstrassCurve ℤ_[p]) : Prop :=
  (p : ℤ_[p]) ∣ W.a₃ ∧ (p : ℤ_[p]) ∣ W.a₄ ∧ (p : ℤ_[p]) ∣ W.a₆ ∧ (p : ℤ_[p]) ∣ W.b₂

noncomputable def w416330 (W : WeierstrassCurve ℤ_[p]) : ℤ_[p] :=
  W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ -
    27 * W.a₆ ^ 2

def w213565 (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  w022120 W 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3) ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₂

def w195938 (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  if Odd n then ¬ (p : ℤ_[p]) ^ (n + 4) ∣ W.b₆
  else ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆

def w727919 (W : WeierstrassCurve ℤ_[p]) : w594332 → Prop
  | .w316087 n => (p : ℤ_[p]) ^ n ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ ∧
      (n = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  | .w795114 => w233671 W ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | .w832021 => w233671 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | .w312668 => w233671 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈ ∧
      ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₆
  | .w401001 0 => w022120 W 1 1 2 2 3 ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ w416330 W
  | .w401001 (n + 1) => w213565 W (n + 1) ∧ w195938 W (n + 1)
  | .w164508 => w022120 W 1 2 2 3 4 ∧ ¬ (p : ℤ_[p]) ^ 5 ∣ W.b₆
  | .w254273 => w022120 W 1 2 3 3 5 ∧ ¬ (p : ℤ_[p]) ^ 4 ∣ W.a₄
  | .w977806 => w022120 W 1 2 3 4 5 ∧ ¬ (p : ℤ_[p]) ^ 6 ∣ W.a₆

def w990196 (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) : Prop :=
  ∃ C : VariableChange ℚ_[p], C • E = W.baseChange ℚ_[p]

def w125112 (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {f | ∃ (W : WeierstrassCurve ℤ_[p]) (κ : w594332), w990196 W E ∧ w727919 W κ ∧
    f + κ.w514445 = W.Δ.valuation + 1}

noncomputable def w171622 (E : WeierstrassCurve ℚ_[p]) : ℕ := sInf (w125112 E)

noncomputable def v579723 (E : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    (p : ℕ) ^ w171622 (E.baseChange ℚ_[p])

def w550381 : Type :=
  Quotient (MulAction.orbitRel (VariableChange ℚ) (WeierstrassCurve ℚ))

def w708565 (E : WeierstrassCurve ℚ) : w550381 := Quotient.mk _ E

def w979476 (X : ℝ) : Set w550381 :=
  {κ | ∃ E : WeierstrassCurve ℚ, w708565 E = κ ∧ E.Δ ≠ 0 ∧ (v579723 E : ℝ) ≤ X}

def w923474 (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

noncomputable def w943603 (p : ℕ) (A B : ℤ) : ℕ :=
  if h : p.Prime then
    haveI : Fact p.Prime := ⟨h⟩
    w171622 ((w923474 A B).baseChange ℚ_[p])
  else 0

end w387988.w007212
