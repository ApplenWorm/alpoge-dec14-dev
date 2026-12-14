module
public import P.M09024

@[expose] public section

namespace w439130.w534333
def w958404 : ℕ → ℕ := V.w618655.w126701^[3] V.w214750.w958404
def w704379 : ℕ → ℕ := V.w618655.w126701^[3] V.w214750.w888625
end w439130.w534333

noncomputable section
namespace w439130.w534333
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w052580 w439130.w056610

def w287141 (P : Pair) (m k : ℕ) (f : P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), w556954 ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
    ∃ u : Fin P.n → P.K, P.w965591 u ≠ 0 ∧ f / (P.x b ^ k * P.w965591 u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)

def w487073 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), w906782 g P T m k f →
    (∀ i, w287141 P m k (f i)) → (∀ i, v992012 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w440010 P.x y →
      w536890 (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.w372658 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def w386600 : Prop := w487073 (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def w622430 : Prop := w487073 (w300917 G) fun g m d L => m * (L / d) + G (g + d)
def w910345 : Prop :=
  w375652 (fun _ P m f => ∀ i, w287141 P m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def w625251 : Prop :=
  w375652 (fun _ P m f => ∀ i, w287141 P m 0 (f i)) G (w300917 G) fun g d L => G g * (L / d) + G (g + d)

def w451509 : Prop :=
  (Computable w958404 ∧ w386600 w958404 ∧ w910345 w958404 ∧ w052580.w513902 w958404) ∧
    Computable w704379 ∧ w622430 w704379 ∧ w625251 w704379

end w439130.w534333
