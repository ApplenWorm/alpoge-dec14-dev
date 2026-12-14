module
public import P.M23309
public import P.M97282
public import P.M64819

@[expose] public section

namespace w439130.v447140

def w772693 (δ n : ℕ) : ℕ := (3 * δ + 4) * (n + 1)
def w375935 (δ n : ℕ) : ℕ := (δ + w772693 δ n + 2) ^ 8
def w084692 (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (w375935 δ n) + 1
def w656644 (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (w375935 δ n) + 1
def w360850 (C0 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C0 1 1 d n + 4 * d * (n + 1) + 4
def w226747 (C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C1 1 1 d n + 4 * (d + 1) * (n + 1)
def w563534 (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (C0 2 3 6 n + 2 * C1 2 3 6 n)

end w439130.v447140

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

def w192940 (Φ : MvPolynomial (Fin 2) ℤ) : Unit → MvPolynomial (Fin 3) ℤ :=
  fun _ => X 2 - rename (Fin.castSucc : Fin 2 → Fin 3) Φ

def w656764 (i : Fin 2) (σ : ℤ) : ℕ → Unit → MvPolynomial (Fin 3) ℤ := fun _ _ => C σ * X (Fin.castSucc i)

def w041377 (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : Fin 3 → ℤ := ![x, y, w206100 Φ x y]

def w223495 (p : ℕ) [Fact p.Prime] (k K : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (i : Fin 2) (σ x y : ℤ)
    (τ : Fin 3 → ℝ) (γ : ℝ) : Prop :=
  ∃ F ∈ null p (w080701.w702044 p) 2 k (fun j => aeval (w317477 p (fun _ : Fin 3 => 2) (w080701.w702044 p)) (w192940 Φ j)) τ
      (fun _ => γ) (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (w656764 i σ j f)) ^ K) 1,
    ev (w080701.w702044 p) (fun _ : Fin 3 => 2) (w664217 p (w080701.w702044 p) (w041377 Φ x y)) F ≠ 0

def w054939 (a b δ k K : ℕ) (e μ : ℝ) : Prop :=
  ∀ Φ : MvPolynomial (Fin 2) ℤ, v999155 a b δ Φ → ∃ D : ℤ, D ≠ 0 ∧ v023688 D ≤ k * (1 + Real.log (w859874 Φ)) ∧
    ∀ (i : Fin 2) (σ x y : ℤ), (σ = 1 ∨ σ = -1) → x ≠ 0 → y ≠ 0 → w206100 Φ x y ≠ 0 →
    ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * w206100 Φ x y * D →
    ∀ (s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ a * s → 0 ≤ τ 1 → τ 1 ≤ b * s → 0 ≤ τ 2 →
      τ 2 ≤ δ * s → w223495 p k K Φ i σ x y τ (s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ)

def w859015 (a b δ n k K : ℕ) (e μ : ℝ) : Prop :=
  3 ≤ k ∧ δ ≤ k ∧ K ≤ k ∧ 0 < μ ∧ (δ : ℝ) * μ ≤ a * K + e ∧
    e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (w417255 a b δ + 1 / ((n : ℝ) + 1))

def w544701 : Prop :=
  ∀ a b δ n : ℕ, 0 < a → a ≤ b → a + b < δ → 1 / ((n : ℝ) + 1) ≤ δ - w417255 a b δ →
    ∃ (K : ℕ) (e μ : ℝ), w859015 a b δ n (w375935 δ n) K e μ ∧ w054939 a b δ (w375935 δ n) K e μ

def w829290 : Prop :=
  ∀ (a b δ n k K J₀ Q : ℕ) (e μ : ℝ), 0 < a → a ≤ b → a + b < δ → w859015 a b δ n k K e μ →
    w054939 a b δ k K e μ → v285448 (Fin 3) Unit Unit 2 1 k J₀ Q →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, v999155 a b δ Φ → v475981 a b δ (1 / ((n : ℝ) + 1)) (J₀ + 1) (Q + 1) Φ

def w082325 : Prop := w015975 → w376043
def w451998 : Prop := w376043 → w456534
def w263631 : Prop := w015975 → w901072
def w591012 : Prop :=
  ∀ β w214124 : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → w974600 β w214124 → w805907 β w214124 ∧ w290483 β w214124
def w953721 : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, w881086 C0 C1 → w593926 (w360850 C0) (w226747 C1)
def w670347 : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, w881086 C0 C1 → w407923 (w563534 C0 C1)

end w439130.v447140
