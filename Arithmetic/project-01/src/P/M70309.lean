module
public import P.M51912

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v633830
open w351061 NumberField MvPolynomial Module

def v468098 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F] [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), w991101 T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤ μ.totalDegree ∧
    w991101 (T.erase j) (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def v752461 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : v750023 σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, v992012 g (ρ i)) → S.v074912 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), v732650 ρ x v → S.w588642 c (x ∘ .inl) → w899219 g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        w536890 (G g) (x ∘ .inl) ∨ ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G g) ∧ S'.w588642 c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def w587495 : Prop := v468098 → w789465
def w631128 : Prop := ∀ G G', v383889 1 G G' → w634614 G → w349687 G → v752461 G'
def w214198 : Prop := ∀ G G', v383889 1 G G' → v752461 G → w050735 G'

theorem w763276 (w727006 : w648276) (level : w631128) (final : w214198) : w863452 :=
  fun G _ h next step => final _ _ ((w727006 G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end w439130.V.w618655.v633830
