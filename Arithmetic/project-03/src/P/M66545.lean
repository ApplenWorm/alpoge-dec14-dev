module
public import P.M09459
public import P.M11140

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial NumberField w351061 w439130.V.w618655
open w439130.V.w214750.v126221 (subst w030355)
open Fintype (card)

namespace w548160

def w215121 {σ : Type} {r : ℕ} (𝓛 : v963597 σ r) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ

def v456095 {σ : Type} {r : ℕ} (𝓛 : v963597 σ r) : Fin 𝓛.s ↪ σ ⊕ Fin r :=
  𝓛.e.trans ⟨Sum.inl, Sum.inl_injective⟩

def w281190 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : v963597 σ r) (x : σ ⊕ Fin r → ℚ) V A,
  𝓛.w588642 x V A → w991101 (Finset.univ.map (v456095 𝓛)) (fun i => subst 𝓛.c (w215121 𝓛 i)) x

def w104271 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : v963597 σ r) (x : σ ⊕ Fin r → ℚ) V A
  (γ : Type) [Fintype γ] (𝒮 : w156643 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (j : 𝓛.γ → γ) (ϑ : ℚ), c ∘ j = 𝓛.c →
  𝓛.w588642 x V A → 𝒮.v703907 c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.v724479 c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra ℚ S] (t : Fin 𝓛.s → S) (θ : S), w930919 (algebraMap ℚ S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (w930919 (algebraMap ℚ S ∘ c) t θ 𝒮.B) →
    let y := fun l => w930919 (algebraMap ℚ S ∘ c) t θ (𝒮.A l) * Ring.inverse (w930919 (algebraMap ℚ S ∘ c) t θ 𝒮.B)
    (∀ i, w021680 (algebraMap ℚ S ∘ c) y (rename (Sum.map j id) (w215121 𝓛 i)) = 0 ∨ i ∈ Set.range (v456095 𝓛)) ∧
      ∀ i, y (v456095 𝓛 i) = t i) →
  ∀ i l, 𝒮.w481404 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

def w007300 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), v155653 a G G' → w332159 G → w481856 G →
  ∀ (γ σ K : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field K] [Algebra ℚ K] (s r g : ℕ)
    (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (T : Fin s → K) (w769879 : K)
    (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ), card σ + r ≤ a → 𝒮.v074912 ρ (G g) → 1 ≤ H → (∀ k, ht (c k) ≤ G g * H) →
    AlgebraicIndependent ℚ T → w930919 (algebraMap ℚ K ∘ c) T w769879 𝒮.W = 0 →
    w439130.V.w972680.v896987 (algebraMap ℚ K ∘ c) T w769879 𝒮.W → 𝒮.v703907 c t ϑ →
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin s → E) (w741417 : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.v703907 (algebraMap ℚ E ∘ c) t₀ w741417 →
      𝒮.v862333 (algebraMap ℚ E ∘ c) t₀ w741417 (fun b k => (z b k : E)) →
        w739731 (G' g) (G' g * (H + |h|)) t ∨ 𝒮.v862333 c t ϑ fun b k => (z b k : ℚ)

end w548160
end w439130.V.v817492
