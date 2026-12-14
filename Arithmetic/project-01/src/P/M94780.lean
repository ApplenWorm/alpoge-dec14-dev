module
public import P.M93282

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def w069772 (g : ℕ) : Set (Matrix (Fin g) (Fin g) ℂ) :=
  {τ | ((τ + τᵀ).map Complex.im).PosDef}

def w659792 {M : ℕ} (c : w935068 g M) (n : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M

def w302433 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : w935068 g M) (n : Fin g → ℤ) : ℂ :=
  eval (w659792 c n) P * exp (Real.pi * I * (w659792 c n ⬝ᵥ τ *ᵥ w659792 c n) +
    2 * Real.pi * I * (w659792 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))

def w983426 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : w935068 g M) : ℂ :=
  ∑' n : Fin g → ℤ, w302433 M P τ c n

def w825032 (D : Matrix (Fin g) (Fin g) ℂ) : MvPolynomial (Fin g) ℂ :=
  C (Real.pi * I) * ∑ i, ∑ j, C (D i j) * X i * X j

def w296404 (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ τ ∈ w069772 g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
    DifferentiableAt ℂ (fun t : ℂ => F (τ + t • D)) 0

def w414686 : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ₀ : Matrix (Fin g) (Fin g) ℂ),
    τ₀ ∈ w069772 g → ∃ U ∈ 𝓝 τ₀, ∃ b : (Fin g → ℤ) → ℝ, Summable b ∧
      ∀ τ ∈ U, ∀ (c : w935068 g M) (n : Fin g → ℤ), ‖w302433 M P τ c n‖ ≤ b n

def w091291 : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (c : w935068 g M),
    w296404 (fun τ => w983426 M P τ c) ∧
    ContinuousOn (fun τ => w983426 M P τ c) (w069772 g) ∧
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => w983426 M P (Matrix.of τ) c)
      {τ | Matrix.of τ ∈ w069772 g} ∧
    ∀ τ ∈ w069772 g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
      HasDerivAt (fun t : ℂ => w983426 M P (τ + t • D) c)
        (w983426 M (P * w825032 D) τ c) 0

def w889558 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M),
    w667951 M τ c = w983426 M 1 τ c ∧
      (τ ∈ w069772 g → ∀ p : w574215 g,
        w424508 M τ c p = w983426 M (X p.1.1 * X p.1.2) τ c)

def w994056 : Prop :=
  ∀ (g : ℕ) (σ : Type) (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, w296404 (F s) ∧ ContinuousOn (F s) (w069772 g)) →
    ∀ P : MvPolynomial σ ℂ, w296404 (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (w069772 g)

def w895087 : Prop :=
  ∀ g M : ℕ, (∀ c : w935068 g M, w296404 (fun τ => w667951 M τ c) ∧
      ContinuousOn (fun τ => w667951 M τ c) (w069772 g)) ∧
    ∀ f : Frame g M, w296404 (fun τ => w593078 M τ f) ∧
      ContinuousOn (fun τ => w593078 M τ f) (w069772 g)

def w095048 : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), w296404 F →
    ∀ τ₀, w137641 τ₀ → (∀ᶠ τ in 𝓝[{τ | w137641 τ}] τ₀, F τ = 0) → ∀ τ, w137641 τ → F τ = 0

def w297063 : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), w296404 F →
    ∀ V : Set (Matrix (Fin g) (Fin g) ℂ), Convex ℝ V → IsOpen V →
      IsPreconnected {τ | τ ∈ V ∧ w137641 τ ∧ F τ ≠ 0}

def w276099 : Prop :=
  ∀ (g : ℕ) (σ : Type) [Finite σ] (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, w296404 (F s) ∧ ContinuousOn (F s) (w069772 g)) →
    ∀ (P Q : MvPolynomial σ ℂ) (a : Polynomial (MvPolynomial σ ℂ)), a.Monic →
      (∃ τ, w137641 τ ∧ aeval (fun s => F s τ) Q ≠ 0) →
      (∀ τ, w137641 τ → aeval (fun s => F s τ) Q ≠ 0 →
        (a.map (aeval (fun s => F s τ)).toRingHom).eval
          (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | w137641 τ} ∧
        ∀ τ, w137641 τ → aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P

def w334149 : Prop := w414686 → w091291

def w655326 : Prop := w091291 → w889558

def w249750 : Prop :=
  w091291 → w889558 → w994056 → w895087

def w330220 : Prop :=
  w994056 → w095048 → w297063 →
    w276099

end w439130.w611278
