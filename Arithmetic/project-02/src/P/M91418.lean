module
public import P.M79251

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w867066
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def w154780 (Φ : ω.w126505 o ξ) (w : List (Fin Φ.n)) : K →ₗ[k] K :=
  w.foldr (fun j f => (Φ.D j).toLinearMap ∘ₗ f) LinearMap.id

@[simp] theorem w446241 (Φ : ω.w126505 o ξ) (g : K) : w154780 Φ [] g = g := rfl

theorem w392915 (Φ : ω.w126505 o ξ) (j : Fin Φ.n) (w : List (Fin Φ.n)) (g : K) :
    w154780 Φ (j :: w) g = Φ.D j (w154780 Φ w g) := rfl

def w626054 {ι' : Type} (ξ : Fin (r + 1) → K) (σ : ι' → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1))
    (i : ι') : K :=
  aeval (fun l => ξ l / ξ b) (σ i)

end w867066
end w387988.w430892
