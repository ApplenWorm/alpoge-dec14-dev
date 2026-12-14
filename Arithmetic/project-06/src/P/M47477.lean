module
public import P.M61112

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.w233111
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.v621234 w439130.V.w972680
open w439130.V.w214750.v126221 (subst w030355)
open w439130.V.w214750 (v547350)
open w439130.w966260.Core (v827334)
open Fintype (card)

def w732440 : Prop := w030355 → ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  w991101 (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : v294081 K F), v547350 z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧ (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      w991101 (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧ AlgebraicIndependent F (x' ∘ e)

def w424204 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ] (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), v992012 g q → subst c q ≠ 0 → aeval t (subst c q) = 0 →
    w739731 g ((g + 1) * (1 + ∑ k, ht (c k))) t

def w642445 (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K) (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → v992012 g θ → w596923 g W →
  w596923 g B → (∀ l, w596923 g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) → (∀ l, x l ≠ 0) →
  (∀ f, v992012 g (num f) ∧ v992012 g (den f) ∧ w021680 (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    w021680 (algebraMap F K ∘ c) x (den f) ≠ 0) →
  w930919 (algebraMap F K ∘ c) (x ∘ e) (w021680 (algebraMap F K ∘ c) x θ) W = 0 →
  v896987 (algebraMap F K ∘ c) (x ∘ e) (w021680 (algebraMap F K ∘ c) x θ) W →
  w930919 (algebraMap F K ∘ c) (x ∘ e) (w021680 (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, w930919 (algebraMap F K ∘ c) (x ∘ e) (w021680 (algebraMap F K ∘ c) x θ) B * x l =
    w930919 (algebraMap F K ∘ c) (x ∘ e) (w021680 (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : v827334 γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      v225906 (G^[4] g) 𝓜 (v064536 c) ∧ 𝓜.W = W ∧
      w884527 𝓜 (algebraMap F K ∘ c) (x ∘ e) (w021680 (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S), w094771 (v064536 c) c'' →
        w884527 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (w021680 c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * w021680 c'' (v' ∘ co) (den f) = w021680 c'' (v' ∘ co) (num f)) ∧
          ∀ h, w021680 (algebraMap F K ∘ c) x h = 0 → w021680 c'' (v' ∘ co) h = 0

def w238437 : Prop := w556898 → w123252 → ∀ a G, w976274 a G → w481856 G → w642445 G

end w439130.v262029.w988133.w233111
