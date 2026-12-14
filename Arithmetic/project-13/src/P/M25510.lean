import P.M13424
import P.M57360

section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial w351061 w439130.V.w618655 w439130.One
open w439130.V.w214750.v126221 (subst)
open w439130.V.w564828 (w440787)
open Fintype (card)

structure v963597 (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ

attribute [instance] v963597.fintype

namespace v963597
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : v963597 σ r)

def v074912 (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, v992012 g (𝓛.R i)) ∧ ∀ i, v992012 g (𝓛.ρ i)

def v319926 : ℝ := 1 + ∑ k, ht (𝓛.c k)

end v963597

variable (a : ℕ) (G : ℕ → ℕ)

end w439130.V.v817492

end

end

section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial NumberField w351061 w439130.V.w618655
open w439130.V.w564828 (w440787)
open Fintype (card)

structure w156643 (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic

namespace w156643
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ}
  (𝒮 : w156643 γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)

def v739766 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * w930919 c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - w930919 c t ϑ (Polynomial.derivative f) * d 𝒮.W / w930919 c t ϑ
      (Polynomial.derivative 𝒮.W)

def w481404 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.v739766 c t ϑ z (𝒮.A l) / w930919 c t ϑ (𝒮.A l) - 𝒮.v739766 c t ϑ z 𝒮.B / w930919 c t ϑ 𝒮.B

def v015178 (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.w481404 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det

end w156643

variable (a : ℕ) (G : ℕ → ℕ)

end w439130.V.v817492

end

end
