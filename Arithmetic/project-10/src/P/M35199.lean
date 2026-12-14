import P.M23309

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

def w468242 (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)

def w714063 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, M => 2 * M + w714063 l (8 * (2 * M + 1) ^ 2)

def w424983 (d n M : ℕ) : ℕ := w714063 (n * d) M

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

def w776062 (s k Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ l, v023688 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) ∧
  (∀ i, v665907 k Q J (ρ i) ∧ eval z (ρ i) = 0) ∧
  (∀ j < s, (∀ f, v665907 k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        v023688 (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (v023688 (eval z (u j f)) / J))

def w071004 (n s k p : ℕ) [Fact p.Prime] (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ F ∈ null p (w080701.w702044 p) n k (fun i => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ i)) τ γ
        (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (w080701.w702044 p) (fun _ : ι => n) (w664217 p (w080701.w702044 p) z) F = 0
end

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)

def w440257 : w667447 ι V → Submodule (w080701.w702044 p) (w722469 p dep (w080701.w702044 p) N)
  | .t z T θ => (w084218 dep _ (w664217 p _ (y z)) (w502878 T) (θ * N)).comap (w722469 p dep (w080701.w702044 p) N).subtype
  | .c ω γ => (w240864 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (w722469 p dep (w080701.w702044 p) N).subtype

def w465421 : w689164 (w667447 ι V) → Submodule (w080701.w702044 p) (w722469 p dep (w080701.w702044 p) N)
  | .atom a => w440257 p dep N y a
  | .sup x x' => w465421 x ⊓ w465421 x'
  | .inf x x' => w465421 x ⊔ w465421 x'
end

end w439130.w949381
