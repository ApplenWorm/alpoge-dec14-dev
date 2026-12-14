module
public import P.M38960

@[expose] public section

namespace w387988.w007212

open w387988.w304991 WeierstrassCurve

def w411796 {p : ℕ} [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) : Prop :=
  ∃ r s t : ℤ_[p], W' = (⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W

def w552312 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c : ℤ_[p]), ¬ (p : ℤ_[p]) ∣ a → (p : ℤ_[p]) ∣ b ^ 2 - 4 * a * c →
    ∃ x : ℤ_[p], (p : ℤ_[p]) ∣ 2 * a * x + b ∧ (p : ℤ_[p]) ∣ a * x ^ 2 + b * x + c

def w766270 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c : ℤ_[p]),
    (p : ℤ_[p]) ∣ a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2 →
    ∃ x : ℤ_[p], (p : ℤ_[p]) ∣ 3 * x ^ 2 + 2 * a * x + b ∧
      (p : ℤ_[p]) ∣ x ^ 3 + a * x ^ 2 + b * x + c

def w630730 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), (p : ℤ_[p]) ∣ W.Δ → (p : ℤ_[p]) ∣ W.c₄ →
    ∃ W' : WeierstrassCurve ℤ_[p], w411796 W W' ∧ w233671 W'

def w218114 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), w233671 W →
    (p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W.b₆ →
    ∃ W' : WeierstrassCurve ℤ_[p], w411796 W W' ∧ w022120 W' 1 1 2 2 3

def w059817 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    (w022120 W 1 1 2 2 3 → (p : ℤ_[p]) ^ 7 ∣ w416330 W →
      ∃ W' : WeierstrassCurve ℤ_[p], w411796 W W' ∧ w022120 W' 1 1 2 3 4) ∧
    (w022120 W 1 2 2 3 4 → (p : ℤ_[p]) ^ 5 ∣ W.b₆ →
      ∃ W' : WeierstrassCurve ℤ_[p], w411796 W W' ∧ w022120 W' 1 2 3 3 5)

def w587004 : Prop := w552312 → w766270 → w059817

def w242093 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → w213565 W n →
    ¬ w195938 W n →
    ∃ W' : WeierstrassCurve ℤ_[p], w411796 W W' ∧ w213565 W' (n + 1)

def w765235 : Prop := w552312 → w242093

def w807167 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → w213565 W n →
    (p : ℤ_[p]) ^ (n + 6) ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ W.c₄ ∧ (p ≠ 2 → ¬ (p : ℤ_[p]) ^ 3 ∣ W.c₄)

def w683393 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 →
    ∃ W' : WeierstrassCurve ℤ_[p], w411796 W W' ∧
      ((∃ κ, w727919 W' κ) ∨ w022120 W' 1 2 3 4 6)

def w046779 : Prop := w630730 → w218114 → w059817 → w242093 → w807167 → w683393

def w658355 : Prop := w683393 → w047166

def w089260 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), w411796 W W' →
    w233671 W → w233671 W' →
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 2 ∣ W'.a₆) ∧
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W'.b₈) ∧
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W.b₆ →
      (p : ℤ_[p]) ^ 3 ∣ W'.b₆)

def w131688 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), w411796 W W' →
    (w022120 W 1 1 2 2 3 → w022120 W' 1 1 2 2 3 →
      (p : ℤ_[p]) ^ 7 ∣ w416330 W → (p : ℤ_[p]) ^ 7 ∣ w416330 W') ∧
    (w022120 W 1 1 2 3 4 → w022120 W' 1 1 2 3 4 →
      (p : ℤ_[p]) ^ 2 ∣ W.a₂ → (p : ℤ_[p]) ^ 2 ∣ W'.a₂)

def w723266 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), w411796 W W' →
    (w022120 W 1 2 2 3 4 → w022120 W' 1 2 2 3 4 →
      (p : ℤ_[p]) ^ 5 ∣ W.b₆ → (p : ℤ_[p]) ^ 5 ∣ W'.b₆) ∧
    (w022120 W 1 2 3 3 5 → w022120 W' 1 2 3 3 5 →
      (p : ℤ_[p]) ^ 4 ∣ W.a₄ → (p : ℤ_[p]) ^ 4 ∣ W'.a₄) ∧
    (w022120 W 1 2 3 4 5 → w022120 W' 1 2 3 4 5 →
      (p : ℤ_[p]) ^ 6 ∣ W.a₆ → (p : ℤ_[p]) ^ 6 ∣ W'.a₆)

def w848555 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (n : ℕ), w411796 W W' → 1 ≤ n →
    w213565 W n → w213565 W' n → w195938 W n → w195938 W' n

def w304563 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (κ : w594332),
    w411796 W W' → w727919 W κ →
    (∀ κ' : w594332, w727919 W' κ' → κ = κ') ∧ ¬ w022120 W' 1 2 3 4 6

def w761213 : Prop :=
  w089260 → w131688 → w723266 → w848555 → w304563

def w017266 : Prop := w304563 → w747375

def w446607 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : w594332), W.Δ ≠ 0 →
    w727919 W κ → κ.w514445 ≤ W.Δ.valuation + 1

def w876223 : Prop := w807167 → w446607

def w437978 : Prop := w747375 → w446607 → w630337

def w599256 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (κ : w594332) (T : ℕ), 7 ≤ T →
    (∀ n, κ = .w401001 n → n + 5 ≤ T) → W'.a₁ = W.a₁ → W'.a₂ = W.a₂ → W'.a₃ = W.a₃ →
    (p : ℤ_[p]) ^ T ∣ W'.a₄ - W.a₄ → (p : ℤ_[p]) ^ T ∣ W'.a₆ - W.a₆ → W'.Δ ≠ 0 →
    W'.Δ.valuation = W.Δ.valuation → W.Δ ≠ 0 → w727919 W κ → w727919 W' κ

def w713863 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : ℤ) (W : WeierstrassCurve ℤ_[p]), w160820 A B ≠ 0 →
    w990196 W ((w923474 A B).baseChange ℚ_[p]) →
    W.Δ ≠ 0 ∧
    (padicValInt p (16 * w160820 A B) < W.Δ.valuation → 48 * (p : ℤ_[p]) ^ 4 ∣ W.c₄) ∧
    ∀ (A' B' : ℤ) (M T : ℕ), A ≡ A' [ZMOD (p : ℤ) ^ M] → B ≡ B' [ZMOD (p : ℤ) ^ M] →
      2 * T + padicValInt p (16 * w160820 A B) ≤ 2 * M + W.Δ.valuation →
      3 * T + 6 + padicValInt p (16 * w160820 A B) ≤ 3 * M + W.Δ.valuation →
      ∃ W' : WeierstrassCurve ℤ_[p], w990196 W' ((w923474 A' B').baseChange ℚ_[p]) ∧
        W'.a₁ = W.a₁ ∧ W'.a₂ = W.a₂ ∧ W'.a₃ = W.a₃ ∧ (p : ℤ_[p]) ^ T ∣ W'.a₄ - W.a₄ ∧
        (p : ℤ_[p]) ^ T ∣ W'.a₆ - W.a₆ ∧
        W'.Δ * (w160820 A B : ℤ_[p]) = W.Δ * (w160820 A' B' : ℤ_[p])

def w485415 : Prop :=
  w713863 → w599256 → w807167 → w551861 w943603

def w537325 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (κ : w594332),
    W.Δ ≠ 0 → w727919 W κ → ¬ ((p : ℤ_[p]) ^ 4 ∣ W.c₄ ∧ (p : ℤ_[p]) ^ 12 ∣ W.Δ) ∧
    (¬ (p : ℤ_[p]) ∣ W.Δ → κ.w514445 = W.Δ.valuation + 1) ∧
    ((p : ℤ_[p]) ∣ W.Δ → ¬ (p : ℤ_[p]) ∣ W.c₄ → 1 + κ.w514445 = W.Δ.valuation + 1) ∧
    ((p : ℤ_[p]) ∣ W.Δ → (p : ℤ_[p]) ∣ W.c₄ → 2 + κ.w514445 = W.Δ.valuation + 1)

def w129317 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (κ : w594332),
    (∀ n, κ ≠ .w316087 n) → (∀ n, κ ≠ .w401001 (n + 1)) → W.Δ ≠ 0 → w727919 W κ →
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = κ.w514445 + 1

def w908435 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → W.Δ ≠ 0 →
    w213565 W n → w195938 W n → (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = n + 6

def w126305 : Prop := w129317 → w908435 → w807167 → w537325

def w900096 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ A B : ℤ, w448887 p A B → w160820 A B ≠ 0 →
    w943603 p A B = w059455 p A B

def w316207 : Prop := w047166 → w537325 → w900096

def w962305 : Prop := w900096 → w468904

def w936069 : Prop :=
  ∀ (C : VariableChange ℚ) (E : WeierstrassCurve ℚ), v579723 (C • E) = v579723 E

def w530113 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ A B : ℤ, w102580 A B ∧ w160820 A B ≠ 0 ∧
    w708565 (w923474 A B) = w708565 E

def w140898 : Prop :=
  ∀ A B A' B' : ℤ, w102580 A B → w102580 A' B' →
    w708565 (w923474 A B) = w708565 (w923474 A' B') → A = A' ∧ B = B'

def w711561 : Prop :=
  ∀ X : ℝ, Set.BijOn (fun q : ℤ × ℤ => w708565 (w923474 q.1 q.2))
    (w625010 w943603 X) (w979476 X)

def w570965 : Prop :=
  w530113 → w140898 → w936069 → w468904 →
    w711561

end w387988.w007212
