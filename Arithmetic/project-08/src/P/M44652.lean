module
public import P.M23309

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130
open w357961 w357961.w560388.w846893 MvPolynomial NumberField

def w959740 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

def w066321 (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
def w148855 (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
def w330191 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
def w949398 (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (w330191 k k + w148855 k + w066321 k)
def w281334 (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)

theorem w435928 (F : Type) [Field F] [NumberField F] : 1 ≤ w959740 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold w959740
  linarith

theorem w562147 (k : ℕ) : 0 < w949398 k := by
  unfold w949398 w066321
  positivity

theorem w161663 (k : ℕ) : k ^ 2 ≤ w949398 k := by
  unfold w949398
  have h1 : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
  have h2 : 1 ≤ w330191 k k + w148855 k + w066321 k := by
    have : 0 < w066321 k := by unfold w066321; positivity
    omega
  calc k ^ 2 ≤ (k + 1) ^ 2 * 1 := by rw [mul_one]; exact h1
    _ ≤ 32 * (k + 1) ^ 2 * (w330191 k k + w148855 k + w066321 k) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) h2

structure w942775 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  rank : Module.finrank ℚ F = d
  monic : f.Monic
  w351132 : f.natDegree = d
  root : Polynomial.aeval θ f = 0
  indep : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  w096180 : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne : Δ ≠ 0
  w870490 : v023688 Δ ≤ w066321 d * w959740 F
  w769716 : ∀ i, v023688 (f.coeff i) ≤ w066321 d * w959740 F
  hθ : Real.log (max 1 (house (θ : F))) ≤ w066321 d * w959740 F
  coord : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  w292465 : ∀ x a, v023688 (co x a) ≤ Real.log (max 1 (house (x : F))) + w066321 d * w959740 F

def w475112 {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

def w955465 {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) : MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf

def w084053 (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k' : ℕ) (ρ' : κ → MvPolynomial ι ℤ)
    (τ' : ι → ℝ) (γ' : ℕ → ℝ) (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ null (φ := Unit) p (w080701.w702044 p) n k' (fun i => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ' i)) τ' γ'
      (fun j _ => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (w080701.w702044 p) (fun _ : ι => n) (w664217 p (w080701.w702044 p) z') G = 0

def w673758 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (σ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p))) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (w080701.w702044 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => w317477 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, w199037 p _ _ (X (u j, i))) ^ g j) s,
        ev (w080701.w702044 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end w439130
