import P.M71333
import P.M66545
import P.M29136

noncomputable section
namespace w439130.v262029.v819083.w964330
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.v817492.w548160
open w439130.V.w214750.v126221 (subst)
open w439130.v274497 (w588642 v319926)
open Fintype (card)

def w281190 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : v963597 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, w588642 𝓛 c₀ x V A →
    w991101 (Finset.univ.map (v456095 𝓛)) (fun i => subst c₀ (w215121 𝓛 i)) x

def w104271 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : v963597 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (γ : Type) [Fintype γ] (𝒮 : w156643 γ 𝓛.s (σ ⊕ Fin r))
  (c : γ → F) (j : 𝓛.γ → γ) (ϑ : F), c ∘ j = c₀ → w588642 𝓛 c₀ x V A →
  𝒮.v703907 c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.v724479 c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra F S] (t : Fin 𝓛.s → S) (θ : S), w930919 (algebraMap F S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (w930919 (algebraMap F S ∘ c) t θ 𝒮.B) →
    let y := fun l => w930919 (algebraMap F S ∘ c) t θ (𝒮.A l) * Ring.inverse (w930919 (algebraMap F S ∘ c) t θ 𝒮.B)
    (∀ i, w021680 (algebraMap F S ∘ c) y (rename (Sum.map j id) (w215121 𝓛 i)) = 0 ∨ i ∈ Set.range (v456095 𝓛)) ∧
      ∀ i, y (v456095 𝓛 i) = t i) →
  ∀ i l, 𝒮.w481404 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

def w218433 : Prop := w281190 → w104271
end w439130.v262029.v819083.w964330
