import P.M35376
import P.M28137

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

omit [Fintype ι] in
theorem w579525 {T T' : Finset ι} (h : T ⊆ T') (l : ι) : w502878 T l ≤ w502878 T' l := by
  unfold w502878
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [Fintype ι] [DecidableEq ι] in
theorem w215266 {dep : ι → ℕ} {y : w300491 p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    w084218 dep K y ω θ ≤ w084218 dep K y ω' θ :=
  fun _ hQ => w230301.2 fun a ha => lt_of_lt_of_le (w230301.1 hQ a ha) (w946431 h a)

theorem w241834 [CharP K p] {dep : ι → ℕ} {y y' : ι → ℤ} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) :
    w084218 dep K (w664217 p K y) (w502878 T) θ = w084218 dep K (w664217 p K y') (w502878 T) θ := by
  refine w958461 fun l hl => w049429 ?_
  have hT : l ∈ T := by
    by_contra h'
    exact hl (by simp [w502878, h'])
  exact h l hT
end

theorem w055321 : w335713 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [w241834 h]
  exact w215266 (w579525 hT)

end w439130.w949381
