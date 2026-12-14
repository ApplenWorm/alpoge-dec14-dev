module
public import P.M61112
public import P.M95690

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.w233111
open MvPolynomial w439130.V.w618655 w439130.V.v817492
open w439130.V.w214750.v126221 (subst)
open Fintype (card)

def v452367 {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → MvPolynomial ι K :=
  Sum.elim X fun o => o.elim (∑ l, C (x l) * X l) fun i => C (t i)

def w652857 {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (μ : ι → ℕ) (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → K :=
  Sum.elim (fun l => (μ l : K)) fun o => o.elim (∑ l, (μ l : K) * x l) t

variable (a : ℕ) (G : ℕ → ℕ)

def w311493 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [CharZero F] [Field K] [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
  (∀ i, v992012 g (ρ i)) → w991101 (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ P : MvPolynomial (γ ⊕ (ι ⊕ Option (Fin s))) ℤ, v992012 (G g) P ∧ subst c P ≠ 0 ∧
      aeval (v452367 x (x ∘ e)) (subst c P) = 0

def w080192 : Prop := ∀ (s : ℕ) (F K ι : Type) [Field F] [CharZero F] [Field K] [Algebra F K] [Fintype ι]
  (W : MvPolynomial (ι ⊕ Option (Fin s)) F) (x : ι → K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (v452367 x t) W = 0 → ∃ (V : MvPolynomial (ι ⊕ Option (Fin s)) F) (μ : ι → ℕ), V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ (∀ l, μ l ≤ W.totalDegree) ∧ aeval (w652857 μ x t) V = 0 ∧
    aeval (w652857 μ x t) (pderiv (.inr none) V) ≠ 0 ∧
    ∀ l, x l * aeval (w652857 μ x t) (pderiv (.inr none) V) = -aeval (w652857 μ x t) (pderiv (.inl l) V)

def w681319 : Prop := ∀ (s : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K]
  (W : MvPolynomial (Option (Fin s)) F) (ϑ : K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (fun o : Option (Fin s) => o.elim ϑ t) W = 0 → ∃ V : MvPolynomial (Option (Fin s)) F, V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ aeval (fun o : Option (Fin s) => o.elim ϑ t) V = 0 ∧ 0 < V.degreeOf none ∧
    ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < V.degreeOf none →
      b.eval₂ (aeval t).toRingHom ϑ = 0 → b = 0

def w552629 : Prop := ∀ a G, w976274 a G → w737740 a G → w311493 a G^[2]

end w439130.v262029.w988133.w233111
