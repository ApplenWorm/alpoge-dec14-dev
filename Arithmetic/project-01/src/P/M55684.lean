import P.M71333
import P.M66545

noncomputable section
namespace w439130.v262029.v819083.w964330
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.v817492.w548160
open w439130.V.w214750.v126221 (subst)
open w439130.v274497 (w588642 v319926)
open Fintype (card)

def w570292 : Prop := ∀ (F γ ι K S : Type) [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
  (c : γ → F) (T : ι → K) (Θ : K) (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), AlgebraicIndependent F T →
  W.Monic → w972680.v896987 (algebraMap F K ∘ c) T Θ W → w930919 (algebraMap F K ∘ c) T Θ W = 0 →
  w930919 (algebraMap F K ∘ c) T Θ P = 0 → ∀ (t : ι → S) (θ : S), w930919 (algebraMap F S ∘ c) t θ W = 0 →
    w930919 (algebraMap F S ∘ c) t θ P = 0

def w675809 : Prop := ∀ (F γ ι K : Type) [Field F] [Fintype ι] [DecidableEq ι] [Field K] [Algebra F K]
  (A : Subring K) (φ : A →+* F) (c : γ → F) (w929975 : γ → A), (∀ k, (w929975 k : K) = algebraMap F K (c k)) →
  (∀ k, φ (w929975 k) = c k) → ∀ (T : Finset ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (xA : ι → A) (x : ι → F),
  (∀ l, φ (xA l) = x l) → (∀ i ∉ T, aeval (fun l => (xA l : K)) (subst c (ρ i)) = 0) →
  w991101 T (fun i => subst c (ρ i)) x → w991101 T (fun i => subst c (ρ i)) fun l => (xA l : K)

def w885648 (G : ℕ → ℕ) : Prop := ∀ (F γ K : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s N : ℕ) (c : γ → F) (T : Fin s → K) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F),
  v992012 N q → w021680 (algebraMap F K ∘ c) T q ≠ 0 → w021680 c t q = 0 →
    w739731 N (G N * (1 + ∑ k, ht (c k))) t

def w727857 : Prop := ∀ (F γ σ K : Type) [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  [Field K] [Algebra F K] (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F)
  (e : Fin s ↪ σ) (x' : σ ⊕ Fin r → K) (w769879 : K), AlgebraicIndependent F (fun j => x' (.inl (e j))) →
  w972680.v896987 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) w769879 𝒮.W →
  w930919 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) w769879 𝒮.W = 0 →
  w930919 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) w769879 𝒮.B ≠ 0 →
  (∀ l, w930919 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) w769879 𝒮.B * x' l =
    w930919 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) w769879 (𝒮.A l)) →
  (∀ i, aeval x' (ρ i) = 0) → 𝒮.v225906 ρ c e

end w439130.v262029.v819083.w964330
