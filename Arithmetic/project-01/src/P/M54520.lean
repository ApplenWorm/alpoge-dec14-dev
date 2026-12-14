import P.M01729
import P.M51755

namespace w595962

open Matrix w807688 NumberField

def w418149 (b n : ℕ) (P : ∀ {K : w870640} {A : w589644 K} {e g}, w683817 A e g → Prop) : Prop :=
  ∀ (K : w870640) [NumberField K] (A : w589644 K) (e : w340002 →+* ℂ) (g : ℕ) (F : w683817 A e g),
    Module.finrank ℚ K ≤ b → g ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : w793557 K) (E : v200799 w), n < E.p → w966096 A w) → P F

def w041200 {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) : Prop := w242173.K.w421579 Ω ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ v610481 Ω) ∧ ∀ z ∈ v610481 Ω, k • N *ᵥ z ∈ Λ

def w207923 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
  (W : Matrix (Fin h) (Fin h) ℂ) j Ω, 2 * h ≤ t → w957564 Λ W → w836993 (w382696 W) j →
  w687449 j (-J (Fin h) ℤ) t → w041200 Λ Ω t.factorial → w725534 Ω W (H t).factorial

variable (β : ℕ → ℕ)

def w411605 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, w024036 (β n) n fun {g} Λ =>
  ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
    w957564 Λ Ω ∧ w450381 (H n) Ω ∧ w836993 (w382696 Ω) j ∧ w687449 j (-J _ ℤ) (H n)

def w873559 : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n k, w024036 (β n) n fun Λ =>
  ∀ Ω, w041200 Λ Ω k.factorial → w450381 (H n k) Ω

def w714951 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, w418149 (β n) n fun F =>
  w071226 F.complex (H n).factorial ∧ ∃ E, w223412 F.complex E (H n).factorial

def w116828 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, w418149 (β n) n fun F =>
  ∀ χ, w063272 χ → ∃ E, w223412 F.complex E (H n).factorial ∧ ∀ s, w403993 (F.law s) (χ s) E E

def w038634 : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ ∀ n k,
  ∃ S : ∀ g, Finset (Matrix (v589840 g) (v589840 g) ℝ × Matrix (v589840 g) (v589840 g) ℤ), (∀ g, (S g).card ≤ B n k) ∧
    w418149 (β n) n fun {_ _ _ g} F => ∀ E, w223412 F.complex E k.factorial →
      ∃ x ∈ S g, ∃ a, IsUnit a ∧ v551114 F.complex x.1 a ∧ aᵀ * x.2 * a = E

def w955349 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ β n, w574526 g (min (β n) n) n (B n)

end w595962
