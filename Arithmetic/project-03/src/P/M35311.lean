module
public import P.M65598

@[expose] public section

noncomputable section
namespace w439130.v447140
open MvPolynomial

def w975574 (n d : ℕ) (κ : ℝ) : Prop := w433496 n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)

def w999191 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w285561 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def w001968 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w235207 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def w209558 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w376432 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def w270316 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ w999191 w975574 fun n d t => C (n, d, t)

def w132422 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ w001968 w975574 fun n d t => C (n, d, t)

def w340802 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ w209558 w975574 fun n d t => C (n, d, t)

def w989933 (N C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F →
    w285561 (N d t) d 2 (1 / (2 * ((t : ℝ) + 1))) (C d t) F

def w189940 (N C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F →
    w235207 (N d t) d 2 (1 / (2 * ((t : ℝ) + 1))) (C d t) F

theorem w291239 (C : ℕ → ℕ → ℕ → ℕ) : w213947 C ↔ w999191 w680457 C := Iff.rfl

theorem w321412 (C : ℕ → ℕ → ℕ → ℕ) : w178029 C ↔ w001968 w680457 C := Iff.rfl

theorem w863797 (C : ℕ → ℕ → ℕ → ℕ) : w093200 C ↔ w209558 w680457 C := Iff.rfl

theorem w012160 :
    w975574 40 3 (5 / 2) ∧ 2 * (1 / ((7 : ℕ) + 1 : ℝ)) ≤ (3 : ℕ) - (5 / 2 : ℝ) :=
  ⟨Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩

end w439130.v447140
