module
public import P.M98778

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130

def w244667 (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ v023688 (Algebra.norm ℤ (z (u j))) ≤ k * J ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (v023688 (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → v023688 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (w080701.w702044 p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (w080701.w702044 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => w317477 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, w199037 p _ _ (X (u j, i))) ^ g j) s,
        ev (w080701.w702044 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

def w333841 (B : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → w763284 d ι κ n s k (B k) (B k)

def w930208 : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), 0 < k →
    w763284 d ι κ n s (5 * k ^ 2) J₀ Q → w244667 d ι κ n s k J₀ Q

def w893043 (B w949398 : ℕ → ℕ) (k : ℕ) : ℕ := (B (w949398 k) + 1) * (w949398 k + 1)

def w925951 : Prop :=
  ∀ B w949398 : ℕ → ℕ, w109773 B → w872128 w949398 → w333841 (w893043 B w949398)

end w439130.v447140.v804606
