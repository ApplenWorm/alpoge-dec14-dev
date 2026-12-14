module

public import P.M48366
public import P.M64267
public import P.M02454
public import P.M02878

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017} {sc : w816080} {a b : ℕ → ℝ → ℝ≥0}

theorem w575921 (hab : ∀ m μ, a m μ ≤ b m μ) {Q Q' : ℕ} [NeZero Q] [NeZero Q'] (J : w.w514595 sc Q a)
    (J' : w.w514595 sc Q' b) (hQ : (Q' : ℝ) * sc.T ^ 4 ≤ Q) (hT : w841544 sc) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (w549808 Q Q') J.tow223076.tow889322 J'.tow223076.tow889322 (v670591 sc 1) := by
  exact w423526.w142024 hab J J' hQ hT

theorem w719659 (hab : ∀ m μ, a m μ ≤ b m μ) {Q q : ℕ} [NeZero Q] [NeZero q] (J : w.w514595 sc Q a)
    (w952795 : w.w514595 sc Q b)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (w435889 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (w210099 : w.w514595 sc Q₂ a)
    {ζ : w551197 w sc q b} (hζ : w464626 ζ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : w841544 sc) :
    Le (w549808 Q q) J.tow223076.tow889322 ζ.tow889322 (v670591 sc 1) := by
  exact w809118.w803293 hab J w952795 hQ₂ w435889 w210099 hζ hQ w869645 hT

theorem w504714 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {a b : ℕ → ℝ → ℝ≥0},
    (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.w514595 sc Q a)
    (_J' : w.w514595 sc Q b) {Q₂ : ℕ} [NeZero Q₂] (w210099 : w.w514595 sc Q₂ a) {ζ : w551197 w sc q a} {ζ' : w551197 w sc q' b}, w464626 ζ → w464626 ζ' →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → w841544 sc →
    Le (w549808 q q') ζ.tow889322 ζ'.tow889322 (v670591 sc 2) := by
  exact w087084.w234383

end w920300.w648824
