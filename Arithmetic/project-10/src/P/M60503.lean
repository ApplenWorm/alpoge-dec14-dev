module
public import P.M47790
public import P.M58766

@[expose] public section

namespace w387988

open w387988.w007212 WeierstrassCurve

def w688905 : Prop := w936069 → w515280

def w706697 : Prop := w683393 → w861041

def w301088 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : w594332), w727919 W κ →
    (∀ n, κ ≠ .w316087 n) → (p : ℤ_[p]) ∣ W.c₄ ∧ (p : ℤ_[p]) ^ (κ.w514445 + 1) ∣ W.Δ

def w439901 : Prop := w807167 → w301088

def w638671 (p : ℕ) [Fact p.Prime] (κ : w594332) (e : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ_[p], w727919 W κ → ¬ (p : ℤ_[p]) ^ e ∣ W.Δ

def w849637 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → w213565 W n →
    w195938 W n → (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ ∧ ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.b₈

def w586896 : Prop :=
  w638671 3 .w795114 6 ∧ w638671 3 .w832021 7 ∧ w638671 3 .w312668 8

def w513078 : Prop :=
  w638671 3 .w164508 12 ∧ w638671 3 .w254273 13 ∧
    w638671 3 .w977806 14

def w613114 : Prop := ∀ n : ℕ, w638671 3 (.w401001 n) (n + 10)

def w065164 : Prop := w849637 → w613114

def w745843 : Prop :=
  w638671 2 .w795114 9 ∧ w638671 2 .w312668 11 ∧ w638671 2 .w164508 15

def w398804 : Prop := w638671 2 .w832021 10 ∧ w638671 2 .w254273 16

def w503820 : Prop := w638671 2 (.w401001 0) 13 ∧ w638671 2 .w977806 17

def w131100 : Prop := ∀ n : ℕ, Odd n → w638671 2 (.w401001 n) (n + 13)

def w542155 : Prop := w849637 → w131100

def w334476 : Prop :=
  ∀ n : ℕ, Even n → 1 ≤ n → w638671 2 (.w401001 n) (n + 13)

def w369584 : Prop := w849637 → w334476

def w580777 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → w588313 W →
    ∀ f : ℕ, f = w171622 ((W.baseChange ℚ).baseChange ℚ_[p]) →
      (¬ (p : ℤ) ∣ W.Δ → f = 0) ∧ ((p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄ → f = 1) ∧
        ((p : ℤ) ∣ W.Δ → (p : ℤ) ∣ W.c₄ → 2 ≤ f ∧ f ≤ 2 + padicValNat p 1728)

def w716296 : Prop :=
  w630337 → w861041 → w696498 → w580777

def w314753 : Prop := w580777 → w146202 ∧ w571087

def w612590 : Prop := v579723 (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℚ) = 11

def w343487 : Prop := w630337 → w612590

end w387988
