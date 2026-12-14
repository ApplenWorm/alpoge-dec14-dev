import P.M45695

open scoped BigOperators
noncomputable section
namespace w439130.Flat
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888 Module IsDedekindDomain

section w090445
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {ι κ Ψ : Type}
abbrev w090445 (ι : Type) : Type := v129527 (w080701.w702044 p) fun _ : ι => n
def symbol (f : MvPolynomial ι ℤ) : WittVector p (w090445 p n ι) :=
  eval₂ (Int.castRingHom _) (w317477 p (fun _ : ι => n) (w080701.w702044 p)) f
def w899055 (f : MvPolynomial ι ℤ) : w090445 p n ι := w199037 p _ _ (map (Int.castRingHom (w080701.w702044 p)) f)
def w712334 (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) : Submodule (w080701.w702044 p) (w090445 p n ι) :=
  w783971 p (w080701.w702044 p) n k (fun i => symbol p n (ρ i)) * w271546 p _ _ 1 k
def w011663 (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (w : ι → ℕ) (Λ : MvPolynomial ι ℤ) (μ : Ψ → MvPolynomial ι ℤ) (m : Ψ → ℕ)
    (use : Finset Ψ) (E : ℕ) (P : w090445 p n ι) : Prop :=
  w899055 p n Λ * P ∈ (⨆ ψ ∈ use, Submodule.span (w080701.w702044 p) {w899055 p n (μ ψ)} *
    (w271546 p _ _ 1 k ⊓ w271546 p _ _ (fun l => (w l : ℝ)) ((E : ℝ) - m ψ))) ⊔ w712334 p n k ρ
end w090445

def v121985 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) : ℕ :=
  multiplicity v.asIdeal (Ideal.span {x})
def v296260 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal)
def w232148 {ι : Type} (k : ℕ) (w : ι → ℕ) (f : MvPolynomial ι ℤ) (D : ℕ) : Prop :=
  f.totalDegree ≤ k ∧ (∀ a, |f.coeff a| ≤ 2 ^ k) ∧ f.IsWeightedHomogeneous w D ∧ D ≤ k ^ 2

structure v748001 (F : Type) [Field F] [NumberField F] (n k : ℕ) (ι κ Φ Ψ : Type) where
  θ : ℝ
  w : ι → ℕ
  z : ι → 𝓞 F
  ρ : κ → MvPolynomial ι ℤ
  Λ : Φ → MvPolynomial ι ℤ
  lam : Φ → ℕ
  μ : Φ → Ψ → MvPolynomial ι ℤ
  mu : Φ → Ψ → ℕ
  use : Φ → Finset Ψ
  S : Finset (HeightOneSpectrum (𝓞 F))
  fin : HeightOneSpectrum (𝓞 F) → Φ
  up : HeightOneSpectrum (𝓞 F) → ℕ
  inf : InfinitePlace F → Φ
  V : InfinitePlace F → ℝ
  E : ℕ
  size : w399445 n F ≤ θ ∧ E ≤ k ∧ ∀ l, 0 < w l ∧ w l ≤ k ∧ w780992 n (z l) ∧ w168457 (z l) ≤ w l * θ
  rel : ∀ i, (∃ D, w232148 k w (ρ i) D) ∧ aeval z (ρ i) = 0
  lead : ∀ f, w232148 k w (Λ f) (lam f) ∧ aeval z (Λ f) ≠ 0 ∧ w168457 (aeval z (Λ f)) ≤ lam f * θ
  term : ∀ f, ∀ ψ ∈ use f, w232148 k w (μ f ψ) (mu f ψ) ∧ w168457 (aeval z (μ f ψ)) ≤ mu f ψ * θ
  finite : ∀ v ∈ S, ∀ ψ ∈ use (fin v), aeval z (μ (fin v) ψ) ∈ v.asIdeal ^ up v
  infinite : ∀ v : InfinitePlace F, ∀ ψ ∈ use (inf v),
    v ((aeval z (μ (inf v) ψ) : 𝓞 F) : F) * Real.exp (V v + lam (inf v) * θ) ≤
      v ((aeval z (Λ (inf v)) : 𝓞 F) : F) * Real.exp (mu (inf v) ψ * θ)
  bounded : ∑ v ∈ S, up v * v296260 v + ∑ v : InfinitePlace F, v.mult * |V v| ≤ finrank ℚ F * (k ^ 3 * θ)
  w938749 : finrank ℚ F * ((E + 4) * θ) ≤
    ∑ v ∈ S, ((up v : ℝ) - v121985 v (aeval z (Λ (fin v)))) * v296260 v + ∑ v : InfinitePlace F, v.mult * V v

def v748001.w779492 {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} (c : v748001 F n k ι κ Φ Ψ) (p : ℕ)
    [Fact p.Prime] (P : w090445 p n ι) : Prop :=
  P ∈ w271546 p _ _ 1 k ∧ ∀ f, w011663 p n k c.ρ c.w (c.Λ f) (c.μ f) (c.mu f) (c.use f) (c.E + c.lam f) P

def w485973 (k : ℕ) : ℕ := 1000 * k ^ 4
def w965443 (B : ℕ → ℕ) (k : ℕ) : ℕ := (100 * w485973 k * (B (w485973 k) + 1)) ^ 2

def w516178 (E n a : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype ι] [Fintype κ] [Fintype Φ] [Fintype Ψ] (k : ℕ)
    (c : v748001 F n k ι κ Φ Ψ) (M : 𝓞 F), Fintype.card ι ≤ a → Fintype.card κ ≤ a → Fintype.card Φ ≤ a →
    Fintype.card Ψ ≤ a → a ≤ k → M ≠ 0 → w370835 M ≤ k * c.θ → C k * (1 + Real.log (finrank ℚ F)) ^ E ≤ c.θ →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* v608917 p) (u : v608917 p), IsUnit u ∧ IsUnit (σ M) ∧ k < p ∧
      ∀ P, c.w779492 p P → ev (w080701.w702044 p) (fun _ : ι => n) (fun l => u ^ c.w l * σ (c.z l)) P = 0

def v861628 : Prop := ∀ (E n a : ℕ) (B : ℕ → ℕ), 0 < n → 3 ≤ a → w806389 E n (5 * a ^ 2) B →
  w516178 E n a (w965443 B)

end w439130.Flat
