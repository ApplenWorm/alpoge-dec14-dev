import P.M63639

namespace w439130.w078010
open w439130.V w439130.V.v817492 w439130.V.w618655

namespace w700055

theorem w586498 {τ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial τ ℤ}
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end w700055

theorem w054179 : w700055 := by
  intro σ r 𝓛 g g' hg h
  exact ⟨h.1.trans hg, fun i => w700055.w586498 hg (h.2.1 i),
    fun i => w700055.w586498 hg (h.2.2 i)⟩

end w439130.w078010
