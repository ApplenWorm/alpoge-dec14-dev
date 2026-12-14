module
public import P.M31420

@[expose] public section

namespace w439130.v262029.v131027

open w387988 w351061 Real UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def w663043 (p k : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (m : ℕ) : ℂ :=
  if m = 0 then
    (if a 0 = 0 then -((p : ℂ) * k.factorial)⁻¹ * ∑ s : ZMod p,
      ZMod.stdAddChar (-(a 1 * s)) * (((Polynomial.bernoulli k).eval ((s.val : ℚ) / p) : ℚ) : ℂ) else 0)
  else ((p : ℂ) ^ k * (k - 1).factorial)⁻¹ * ∑ d ∈ m.divisors, ((m / d : ℕ) : ℂ) ^ (k - 1) *
    ((-1) ^ k * (if (d : ZMod p) = a 0 then ZMod.stdAddChar (a 1 * ((m / d : ℕ) : ZMod p)) else 0) +
      if (d : ZMod p) = -a 0 then ZMod.stdAddChar (-(a 1 * ((m / d : ℕ) : ZMod p))) else 0)

def w717208 : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime], 3 ≤ k → ∀ a : Fin 2 → ZMod p, ∃ g : ModularForm (Gamma p) k, ∀ τ,
    (2 * π * Complex.I) ^ k * g τ = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0

def w903053 : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime] (b : ZMod p), 2 ≤ k →
    ∑' n : ℤ, (if (n : ZMod p) = b then ((n : ℂ) ^ k)⁻¹ else 0) =
      (2 * π * Complex.I) ^ k * (-((p : ℂ) * k.factorial)⁻¹ * ∑ s : ZMod p,
        ZMod.stdAddChar (-(b * s)) * (((Polynomial.bernoulli k).eval ((s.val : ℚ) / p) : ℚ) : ℂ))

def w141018 : Prop :=
  ∀ (p k d : ℕ) [Fact p.Prime] (b : ZMod p) (τ : ℍ), 2 ≤ k → 0 < d →
    HasSum (fun r : ℕ => (-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial) * (r : ℂ) ^ (k - 1) *
        ZMod.stdAddChar (b * (r : ZMod p)) * Function.Periodic.qParam p τ ^ (d * r))
      (∑' n : ℤ, if (n : ZMod p) = b then (((d : ℂ) * τ + n) ^ k)⁻¹ else 0)

def w624997 : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (τ : ℍ), 3 ≤ k →
    HasSum (fun m => w663043 p k a m * Function.Periodic.qParam p τ ^ m)
      (((2 * π * Complex.I) ^ k)⁻¹ * ∑' v : Fin 2 → ℤ,
        if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0)

def w258783 : Prop := w903053 → w141018 → w624997

def w376016 : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t →
    ∀ (a : Fin 2 → ZMod p) (m : ℕ), σ (w663043 p k a m) = w663043 p k ![a 0, t * a 1] m

def w345027 : Prop := w717208 → w624997 → w376016 → w334250

end w439130.v262029.v131027
