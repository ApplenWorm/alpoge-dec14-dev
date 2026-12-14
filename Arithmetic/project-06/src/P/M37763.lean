import P.M42997

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w609834

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem w579525 {T T' : Finset ι} (h : T ⊆ T') (l : ι) : w502878 T l ≤ w502878 T' l := by
  unfold w502878
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem w215266 {dep : ι → ℕ} {y : w300491 p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    w084218 dep K y ω θ ≤ w084218 dep K y ω' θ :=
  fun _ hQ => w230301.2 fun a ha => lt_of_lt_of_le (w230301.1 hQ a ha) (w946431 h a)

theorem w037433 [Fintype ι] {dep : ι → ℕ} {y y' : w300491 p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    w084218 dep K y (w502878 T) θ = w084218 dep K y' (w502878 T) θ := by
  refine w958461 fun l hl => w711854.w763967.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [w502878, h'])

end w609834

open w609834 in
theorem w738276 : w609834 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [w037433 h]
  exact w215266 (w579525 hT)

end w439130.w906888.v285448
