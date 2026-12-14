module
public import P.M43764
public import P.M55717
public import P.M80690

@[expose] public section

noncomputable section
namespace w439130.w843312.w448691
open NumberField Module Polynomial IntermediateField w439130.V w351061 w387988.w897473

def w279819 : Prop := ∀ (k L F : Type) [Field k] [Field L] [Algebra k L] [Field F] [NumberField F] (M : Type)
  [Fintype M] (D : M → Derivation k L L) (z : v294081 L F) (S : Finset L) (Ξ : M → Finset L) (E : ℝ),
    (∀ i, (Ξ i).Nonempty) → (∀ i, ∀ u ∈ Ξ i, z.val (D i u / u) ≠ 0) →
    (∀ (w : FinitePlace F) i, (∀ c ∈ S, w (z.val c) = 1) → ∃ u ∈ Ξ i, w (z.val u) = 1) →
    v721114 D z S Ξ E → ∃ (μ : M → InfinitePlace F → ℝ) (ν : M → FinitePlace F → ℝ),
      (∀ i v, 0 < μ i v) ∧ (∀ i w, 0 < ν i w) ∧ (∀ i, (Function.mulSupport (ν i)).Finite) ∧
      (∀ i v, ∀ u ∈ Ξ i, v (z.val (D i u / u)) ≤ μ i v) ∧
      (∀ i w, ∀ u ∈ Ξ i, ((∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1) → w (z.val (D i u / u)) ≤ ν i w) ∧
      (∀ i v, ∃ u ∈ Ξ i, v (z.val (D i u / u)) = μ i v) ∧
      ∑ i, (∑ v, v.mult * Real.log (μ i v) + ∑ᶠ w, Real.log (ν i w)) / finrank ℚ F ≤ E

open Classical in
def w822240 : Prop := w398081 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  ∀ 𝓑 : v354052 k K, 𝓑.v374654 → ∀ (M : Type) [Fintype M] [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ M))
    (j : 𝓑.v185394 ↪ M) (o : M) (a₀ a₁ : 𝓑.v185394), o ∉ Set.range j → a₀ ≠ a₁ → ∀ (w106531 : M → Finset P.L)
    (w457383 w962642 : Finset K), (∀ i, ∀ u ∈ w106531 i, u ∈ P.v121055 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) →
    (∀ u ∈ w457383, 𝓑.D u ≠ 0) → (∀ u ∈ w962642, 𝓑.D u ≠ 0) → ∃ Ξ w264715 : M → Finset P.L,
      w971137 (P.pd ∘ Sum.inr) Ξ ∧ w971137 (P.pd ∘ Sum.inr) w264715 ∧
      (∀ i, w106531 i ∪ (w457383 ∪ w962642).map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ Ξ i ∩ w264715 i) ∧
      (∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ w264715 i) ∧
      ∀ i ∉ insert o (Set.range j), v455516 P j o a₀ a₁ i ∈ Ξ i

def w714809 : Prop := w822240 → w279819 → w024890 → w989307 → w617917 → w538585 →
  w439130.w642147.Frame.v349236.w748709 → w444066

end w439130.w843312.w448691
