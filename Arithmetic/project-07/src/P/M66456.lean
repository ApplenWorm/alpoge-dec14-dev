module
public import P.M09629

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061

def w627449 (g : ℕ) : ℕ := (4 * (g + 1)) ^ 4

def w709765 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (t y : K)
  (g : ℕ) (H : ℝ) (a b : K), v208099 F t y g H a → v208099 F t y g H b →
    v208099 F t y (w627449 g) (w627449 g * (1 + H)) (a + b) ∧
      v208099 F t y (w627449 g) (w627449 g * (1 + H)) (a * b)

def w469656 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (g : ℕ) (H : ℝ) (a : K), w887255 P t y → w027929 P g → v319926 P ≤ H →
    v208099 F t y g H a → v208099 F t y (w627449 g) (w627449 g * (1 + H)) a⁻¹

def w000574 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (a : K), w887255 P t y → D t = 1 →
    w027929 P g → v319926 P ≤ H → v208099 F t y g H a →
      v208099 F t y (w627449^[3] (g + 1)) (w627449^[3] (g + 1) * (1 + H)) (D a)

def w446123 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), w887255 P t y → w027929 P g → v208099 F t y g H a →
    Transcendental F a → FiniteDimensional F⟮a⟯ K ∧ finrank F⟮a⟯ K ≤ 2 * (g + 1) ^ 3

def w281352 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), w887255 P t y → w027929 P g → v208099 F t y g H a →
    {O : v566686 F K | ¬ (a ∈ O.1 ∧ ht (v080867 O a) ≤
      w627449 g * (1 + H + ht (v080867 O t) + ht (v080867 O y)))}.encard ≤ w627449 g

def w911491 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), w887255 P t y → w027929 P g → v208099 F t y g H a →
    a ≠ 0 → {O : v566686 F K | v080867 O a = 0}.encard ≤ 4 * (g + 1) ^ 3

def w427785 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (a b : K), w887255 P t y →
    D t = 1 → w027929 P g → v319926 P ≤ H → v208099 F t y g H a → v208099 F t y g H b → D a ≠ 0 →
      {O : v566686 F K | (w627449^[2] g : ℝ) * (1 + H + ht (v080867 O a)) <
        ht (v080867 O b)}.encard ≤ w627449^[2] g

def w027144 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ), w887255 P t y → D t = 1 → w027929 P g →
    {O : v566686 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ w627449 g

def w715867 : Prop := w709765 → w469656 → w000574
def w318653 : Prop := w189488 → w281352
def w407417 : Prop := w189488 → w446123 → w911491
def w379982 : Prop := w189488 → w446123 → w427785
def w565628 : Prop := w189488 → w911491 → w027144

def w232837 : Prop := w709765 → w469656 → w000574 → w281352 →
  w911491 → w427785 → w027144 → ∀ G G', Lift G G' → w592678 G'

end w387988.w897473
