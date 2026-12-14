import P.M01751

noncomputable section

namespace w439130.w705092.w541206

variable {X : Type} {n g : ℕ}

def w462071 (C : X → w569116 ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (x : X) : ℝ :=
  Real.log (v728589 (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) x)

structure w035260 [TopologicalSpace X] (U : w166840 X n) (C : X → w569116 ℂ g) (G : Finset ℕ) (ψ : X → ℝ) :
    Prop where
  pos : 0 < g
  fibre : ∀ x, (C x).v225906 ∧ (C x).v307400 ∧ (C x).v645707 ∧ (C x).w658876 = G ∧ IsIntegrallyClosed (C x).ring
  w998366 : ∀ j w, U.w418478 fun x => (C x).c j w
  w050328 : U.w021741 ψ
  model : ∀ σ, U.w650034 σ → ∃ N e C', w887255 (C ∘ σ) N e C' ∧ w253765 σ ψ (-e / N)

def w923476 (U : w166840 X n) (C : X → w569116 ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) : Prop :=
  0 < W ∧ (∀ p ∈ P, p.2 ∣ W) ∧ ∀ x ∈ U.Ω, ∃ p ∈ P, (C x).c p.1 p.2 ≠ 0

def w801400 : Prop := ∀ (n g W : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (C : X → w569116 ℂ g)
  (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ)), U.w712291 → w035260 U C G ψ → w923476 U C P W →
    ∀ ε > (0 : ℝ), U.w618655 (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - w462071 C P W + ε • U.α)

def w778971 : Prop := ∀ (g : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X 1) (C : X → w569116 ℂ g) (G : Finset ℕ)
  (ψ : X → ℝ), U.w712291 → w035260 U C G ψ → U.Le ψ 0 → ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, C x = C x'

end w439130.w705092.w541206
