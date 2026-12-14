module
public import P.M70335
public import P.M37426

@[expose] public section

noncomputable section
namespace w439130.w197636
open w351061 MvPolynomial w439130.V w439130.V.w618655 w439130.V.w052580 w439130.w534333 w439130.w777336

def w085488 : Prop := w845069 w452489

def w905754 : Prop := w580344 (fun g _ => w452489 g) fun g r L _ =>
  w452489 g * (L / r + (1 + Real.log (g * r)) ^ w452489 g)

def w346458 (g : ℕ) : ℕ := 2 ^ (3 * (g + 2) ^ 3)

def w341349 : Prop := ∀ (g : ℕ) (K τ : Type) [Field K] [CharZero K] (t : τ → K) (θ : K), AlgebraicIndependent ℚ t →
  IsAlgebraic ℚ θ → w854558 g t θ → w536890 g fun _ : Unit => θ

def w013497 : Prop := ∀ (g : ℕ) (K F : Type) [Field K] [CharZero K] [Field F] (n s : ℕ) (x : Fin s → K)
  (T : Fin n → Fin s) (p : MvPolynomial (Fin s) ℤ) (y : Fin s → F), s ≤ g → gen x = ⊤ → AlgebraicIndependent ℚ (x ∘ T) →
  (∀ b, w854558 g (x ∘ T) (x b)) → v992012 g p → aeval x p ≠ 0 → w440010 x y → aeval y p = 0 →
    w536890 (w719260 2 (10 ^ 6 * (g + 1))) (y ∘ T)

def w231605 : Prop := w634834 w346458
def w199272 : Prop := ∀ G, w634834 G → w926538 fun g => g * G g
def w887888 : Prop := w179014 → w961652 → w089030 →
  (∀ (P : Pair) (k : ℕ) (f : P.K), P.w248041 1 k f → w287141 P 1 k f) → w341349 → w013497 →
  w231605 → (w926538 fun g => g * w346458 g) →
    (w762330 → w085488) ∧ (w989021 → w905754)

end w439130.w197636
