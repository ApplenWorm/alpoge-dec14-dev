import P.M92971
import P.M51845
import P.M01022
import P.M38740
import P.M44092
import P.M10333
import P.M26042
import P.M55993
import P.M73753
import P.M07877
import P.M40590
import P.M97280
import P.M12807
import P.M99711
import P.M90961
import P.M94429
import P.M43443
import P.M01580
import P.M40084
import P.M70940
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w456828.B
open MvPolynomial IntermediateField Module w955610 E291425 w901613 w985791.w524132 w077334.w618655 w077334.v734797 Height
open Fintype (card)
noncomputable section

def w243048 : Prop := ∀ (γ ι κ : Type) [Fintype ι] [Fintype κ] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, v992012 g (Y i)) → (∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), w721449 Y c → ¬ AlgebraicIndependent ℚ c) →
  ∃ μ : MvPolynomial γ ℤ, μ ≠ 0 ∧ v992012 (w429958 M g) μ ∧
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), w721449 Y c → aeval c μ = 0
def w587167 : Prop := ∀ (F τ : Type) [Field F] [CharZero F] (t : τ → F) (a : F) (k : ℕ), ¬ w536890 k t → w854558 k t a →
  ∃ ρ : MvPolynomial (Option τ) ℤ, v992012 (2 ^ k * k) ρ ∧ aeval (fun o => o.elim a t) ρ = 0 ∧
    aeval (fun o : Option τ => o.elim a t) (pderiv none ρ) ≠ 0
def w660822 : Prop := ∀ (σ : Type) [Fintype σ] (e : ℕ), {H : MvPolynomial σ ℤ | v992012 e H}.encard ≤ (T 8 (e + card σ) : ℕ)
def w889322 {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) : Prop :=
  AlgebraicIndependent ℚ y ∧ card τ + card κ ≤ g ∧ ∀ l, w854558 g y (w l)
def w655437 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) (a : L),
  w889322 g y w → w913216 g w a → w854558 (T 8 g) y a
def w288750 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L), w889322 g y w →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ l, 1 ≤ O.valuation (w l)) →
    ∃ R : MvPolynomial κ ℤ, v992012 (T 20 g) R ∧ aeval w R = 0 ∧ R.coeff 0 ≠ 0

end
end w456828.B
