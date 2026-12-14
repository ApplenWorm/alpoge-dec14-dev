import P.M02877
import P.M24923

noncomputable section

open Set Filter Topology Metric

namespace w439130.w705092.w494574.v074912
open w541206 (small w304816)
open w303889 (v015178 v585129 w626629)

def w807706 {X ι : Type} [TopologicalSpace X] (U : w166840 X 1) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (E : ℕ) :
    Prop := ∀ (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), U.w038698 β e σ r →
  ∃ b v : Fin k → ℝ, ∑ i, v i ≤ E * ∑ i, b i ∧ ∀ i, 0 ≤ v i ∧ w253765 (σ i) ψ (-b i) ∧
    ∀ p, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖c p (σ i s)‖ * ‖s‖ ^ (wt p * (b i + v i)) ≤ M

def w956705 : Prop := ∀ (g n : ℕ) (M M' : ℂ → v296206 ℂ g n) (μ : ℂ → ℂˣ) (r : ℝ) (i : Fin n) (j : ℕ), 0 < g → 0 < r →
  (∀ p, DifferentiableOn ℂ (fun s => (M' s).v493246 p) (ball 0 r)) →
  (∀ s ∈ ball (0 : ℂ) r, (M' s).w658876 = (M' 0).w658876 ∧ (M' s).v225906) →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (M s).w232148 (M 0).w658876 ∧ ∃ Φ, (M s).v463352 (M' s) (μ s) Φ) →
    ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(μ s * v015178 (M' s).tow569116 (M 0).tow569116) ^ j * (M s).val i j‖ ≤ B

def w033629 : Prop := ∀ (g n N : ℕ) (e : ℤ) (M M' : ℂ → v296206 ℂ g n), 0 < g → w887255 M N e M' →
  (∀ s, (M s).w232148 (M 0).w658876 ∧ IsIntegrallyClosed (M s).ring) → ∃ v ≥ (0 : ℝ),
    (∀ p : v185394 n, ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(M s).v493246 p‖ * ‖s‖ ^ (p.v668546.toNat * (e / N + v)) ≤ B) ∧
    ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ H, w626629 (M s).tow569116 H →
      c * ‖s‖ ^ (2 * ((∑ a, v585129 (M 0).tow569116 a : ℕ) * (e / N) - v)) ≤ H.det.re

def w913547 : Prop := ∀ (g n : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X 1)
  (M : X → v296206 ℂ g n) (ψ : X → ℝ), 0 < g → U.w169128 → (∀ p, U.w418478 fun x => (M x).v493246 p) →
  (∀ x, (M x).w232148 S₀ ∧ IsIntegrallyClosed (M x).ring) →
  (∀ σ, U.w650034 σ → ∃ N e M', w887255 (M ∘ σ) N e M' ∧ w253765 σ ψ (-e / N)) →
    w807706 U ψ (fun p x => (M x).v493246 p) (fun p => p.v668546.toNat) (∑ i ∈ S₀, i)

def w524132 : Prop := ∀ (k W E : ℕ) (X ι : Type) [TopologicalSpace X] (U : w166840 X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ)
  (wt : ι → ℕ) (P : Finset ι), U.w712291 → U.w021741 ψ → (∀ p, U.w418478 (c p)) → 0 < W → (∀ p ∈ P, wt p ∣ W) →
  (∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0) → (∀ C : w166840 X 1, C.w169128 → (∀ f, U.w418478 f → C.w418478 f) →
    (∀ σ, C.w650034 σ → U.w650034 σ) → w807706 C ψ c wt E) → ∀ ε > (0 : ℝ),
      U.w618655 ((W * (1 + E)) • ψ - (fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)))) + ε • U.α)

def w728196 : Prop := ∀ (E : ℕ) (X ι : Type) [TopologicalSpace X] (U : w166840 X 1) (ψ : X → ℝ) (c : ι → X → ℂ)
  (wt : ι → ℕ), U.w712291 → (∀ p, U.w418478 (c p)) → w807706 U ψ c wt E → U.Le ψ 0 →
    ∀ p, ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, c p x = c p x'

structure w900437 : Prop where
  blocks : w303889.w900437
  w603025 : w303889.w527779
  w276170 : w303889.w915377
  w870754 : w303889.w708044
  w961821 : w303889.w074647
  w113644 : w303889.w990694
  positive : w303889.v939668
  w901120 : w303889.w291194
  w634955 : w304816
  points : w953830

def w732682 : Prop := w900437 → w956705

def w244841 : Prop := w900437 → w956705 → w033629

def w954935 : Prop := v602443 → w900437 → w033629 → w913547

def w987206 : Prop := v602443 → w900437 → w524132

def w949720 : Prop := v602443 → w728196

def w376025 : Prop := v602443 → w900437 → w913547 → w524132 → w728196 → v755423

structure w836271 : Prop where
  w345416 : w732682
  w688126 : w244841
  w481695 : w954935
  w641148 : w987206
  constant : w949720
  w117784 : w376025

theorem w836271.top (s : w836271) (l : v602443) (e : w900437) :
    v755423 := by
  have w345416 := s.w345416 e
  have w688126 := s.w688126 e w345416
  have w481695 := s.w481695 l e w688126
  have w641148 := s.w641148 l e
  have constant := s.constant l
  have w117784 := s.w117784 l e w481695 w641148 constant
  exact w117784

end w439130.w705092.w494574.v074912
