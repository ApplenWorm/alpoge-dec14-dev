import P.M45421
import P.M82343

noncomputable section

namespace w403962.w003258.v633830

open _root_.w351061 NumberField MvPolynomial Module

def w034387 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : w879035 σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, w439130.V.w618655.v992012 g (ρ i)) → S.w016848 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), w439130.V.w618655.v732650 ρ x v →
        S.v145079 c (x ∘ .inl) →
        w304951 g x v → G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
          w439130.V.w618655.w536890 (G g) (x ∘ .inl) ∨
            ∃ (S' : w879035 σ) (c' : S'.γ → F), S'.w016848 (G g) ∧
            S'.v145079 c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def w448598 : Prop :=
  ∀ G G', w439130.V.w618655.v383889 1 G G' → w439130.V.w618655.w634614 G → w389789 G → w034387 G'

def w214198 : Prop :=
  ∀ G G', w439130.V.w618655.v383889 1 G G' → w034387 G → w545073 G'

theorem w763276 (w727006 : w439130.V.w618655.w648276) (level : w448598)
    (final : w214198) :
    w535118 :=
  fun G _ h next step => final _ _ ((w727006 G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end w403962.w003258.v633830
