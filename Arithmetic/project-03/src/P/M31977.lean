module
public import P.M48537

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w437047 {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin (n + 1) → F :=
  Fin.cons (Pi.single 0 1) fun i => Fin.cons (α i) (-Pi.single i 1)

def w607825 {F : Type} [Field F] {n : ℕ} (σ : F →+* ℝ) (α : Fin n → F) (q : ℤ) : Fin (n + 1) → ℤ :=
  Fin.cons q fun i => round ((q : ℝ) * σ (α i))

def w344625 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ),
    LinearIndependent F (fun i => w437047 α (id i)) ∧ w682728 (w437047 α) ≤ w802410 α ∧
      ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (w437047 α (id i) j) *
          (w607825 σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, w155093 (q * σ (α i))

def w278603 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ), q ≠ 0 →
    w646365 (w607825 σ α q) ≤ 2 * Real.exp ((Module.finrank ℚ F : ℝ) * w819823 α) * |(q : ℝ)|

def w852242 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 → ∀ i,
      Real.exp (-((Module.finrank ℚ F : ℝ) * (w819823 α + Real.log (2 * w646365 (w607825 σ α q))))) ≤
        w155093 (q * σ (α i))

def w475640 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
    ∀ y : Fin (n + 1) → ℤ, y ≠ 0 → y ⬝ᵥ w607825 σ α q = 0 →
      Real.log |(q : ℝ)| ≤ Real.log ((n : ℝ) + 1) + Real.log (w646365 y) +
        (Module.finrank ℚ F : ℝ) * (w819823 α + Real.log (((n : ℝ) + 1) * w646365 y))

def w541713 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  (1 + d) + n * d * (3 + d + ((n + 1) + A (n + 1) (n + 1) d (2 * t + 1) +
    d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1))))

end w439130.v447140.v804606
