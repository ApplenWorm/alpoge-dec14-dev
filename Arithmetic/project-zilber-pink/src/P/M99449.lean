import Mathlib
import P.M92753
import P.M48577
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w791284 : w236278 := by
  intro w345179 w305341 G m _ U f hsep v w573381 hinj
  obtain ⟨ψ, hψ, h1, -⟩ := w305341 _ (fun y p => U.x y (f p)) v
    (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.w464246 v w573381) _) hinj
  obtain ⟨N, hN, w194282, w974297⟩ := _root_.eventually_nhds_iff.1 h1
  obtain ⟨K, hK1, hK2, w053404⟩ := U.proper _ (isCompact_closedBall (U.x v) 1)
  have hO : IsOpen {y | y ∈ U.Ω ∧ ∃ γ ∈ U.Γ, w177209 γ y ∈ N} := isOpen_iff_mem_nhds.2 fun y ⟨hy, γ, hγ, h⟩ =>
    Filter.Eventually.and (U.isOpen.mem_nhds hy)
      ((((w345179 G y).2 γ (U.w795163 γ hγ y hy)).1.continuousAt.eventually (w194282.mem_nhds h)).mono fun _ h => ⟨γ, hγ, h⟩)
  have hc := ((hK2.diff hO).image_of_continuousOn (U.w464246.continuousOn.mono fun _ h => hK1 h.1)).isClosed
  refine ⟨ψ, hψ, hN v w974297, ?_⟩
  filter_upwards [closedBall_mem_nhds (U.x v) one_pos, hc.isOpen_compl.mem_nhds (by
    rintro ⟨y, hy, h⟩
    obtain ⟨γ, hγ, h2⟩ := hsep y (hK1 hy.1) v w573381 h
    exact hy.2 ⟨hK1 hy.1, γ, hγ, h2 ▸ w974297⟩)]
  rintro _ h2 h3 ⟨y, hy, rfl⟩
  obtain ⟨γ, hγ, h4⟩ := w053404 y hy h2
  obtain ⟨h5, δ, hδ, w911673⟩ : w177209 γ y ∈ {y | y ∈ U.Ω ∧ ∃ γ ∈ U.Γ, w177209 γ y ∈ N} :=
    by_contra fun h => h3 ⟨_, ⟨h4, h⟩, (U.w050415 γ hγ y hy).2⟩
  rw [← (U.w050415 γ hγ y hy).2, ← (U.w050415 δ hδ _ h5).2]
  exact congrArg U.x (hN _ w911673)

end w228282.w468798
