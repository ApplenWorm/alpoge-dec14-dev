module
public import P.M49709

@[expose] public section

namespace w387988

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem w225099 {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂)
    (h₃ : L.g₃ = L'.g₃) (x : ℂ) : L.weierstrassP =ᶠ[𝓝[≠] x] L'.weierstrassP := by
  have hm : Meromorphic (L.weierstrassP - L'.weierstrassP) :=
    L.meromorphic_weierstrassP.sub L'.meromorphic_weierstrassP
  have h0 : meromorphicOrderAt (L.weierstrassP - L'.weierstrassP) 0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [w632883 h₂ h₃] with z hz
    simp [hz]
  have hx : meromorphicOrderAt (L.weierstrassP - L'.weierstrassP) x = ⊤ := by
    by_contra w713276
    exact (hm.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨x, w713276⟩ 0) h0
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hx] with z hz
  exact sub_eq_zero.mp hz

private theorem w526061 {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂)
    (h₃ : L.g₃ = L'.g₃) : L'.lattice ≤ L.lattice := by
  intro ω hω
  by_contra hL
  have w472461 : meromorphicOrderAt L.weierstrassP ω = meromorphicOrderAt L'.weierstrassP ω :=
    meromorphicOrderAt_congr (w225099 h₂ h₃ ω)
  have hnn := (L.analyticOnNhd_weierstrassP ω hL).meromorphicOrderAt_nonneg
  rw [w472461, L'.order_weierstrassP ω hω] at hnn
  exact absurd hnn (by decide)

theorem w006740 {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂) (h₃ : L.g₃ = L'.g₃) :
    L.lattice = L'.lattice :=
  le_antisymm (w526061 h₂.symm h₃.symm) (w526061 h₂ h₃)

end w387988
