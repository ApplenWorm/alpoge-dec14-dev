import P.M13756
import P.M58801
import P.M56484
import P.M71008
import P.M52671
import P.M95527
import P.M23309
import P.M98778
import P.M29992
import P.M48689
import P.M71087
import P.M07174

section

noncomputable section

namespace w403962.w693281

open w357961 w357961.w560388.w846893 MvPolynomial NumberField

def w153122 (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def w926116 (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def w269377 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def w713114 (k : ℕ) : ℕ :=
  32 * (k + 1) ^ 2 * (w269377 k k + w926116 k + w153122 k)

def w281334 (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)

theorem w103461 (k : ℕ) : k ^ 2 ≤ w713114 k := by
  have : 0 < w153122 k := by unfold w153122; positivity
  calc k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
    _ ≤ w713114 k := by unfold w713114; nlinarith

structure w200268 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  finrank_eq : Module.finrank ℚ F = d
  monic : f.Monic
  natDegree_eq : f.natDegree = d
  aeval_eq_zero : Polynomial.aeval θ f = 0
  linearIndependent : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  w632665 : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne_zero : Δ ≠ 0
  w977616 : w439130.v023688 Δ ≤ w153122 d * w439130.v896959.w627752 F
  w622058 : ∀ i, w439130.v023688 (f.coeff i) ≤ w153122 d * w439130.v896959.w627752 F
  w231143 : Real.log (max 1 (house (θ : F))) ≤ w153122 d * w439130.v896959.w627752 F
  w026292 : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  w430114 :
    ∀ x a, w439130.v023688 (co x a) ≤ Real.log (max 1 (house (x : F))) + w153122 d *
        w439130.v896959.w627752 F

def v089293 {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

def w516089 {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type}
    (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) :
    MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf

def w903762 (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (ρ' : κ → MvPolynomial ι ℤ) (τ' : ι → ℝ) (γ' : ℕ → ℝ)
    (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ w439130.null (φ := Unit) p (w080701.w702044 p) n k
      (fun i => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ' i)) τ' γ'
      (fun j _ => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (w080701.w702044 p) (fun _ : ι => n) (w664217 p (w080701.w702044 p) z') G = 0

def w210520 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p))) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ w439130.null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (w080701.w702044 p) n k
      (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
        (fun l => w317477 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (l, q.2)) (ρ q.1))
      (fun q => τ q.1) γ (fun j _ => (∏ i, w199037 p _ _ (X (u j, i))) ^ g j) s,
    ev (w080701.w702044 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end w403962.w693281
