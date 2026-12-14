import P.M99463
import P.M57397

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w932432 : w288960 := by
  intro hL hF B γ k d φ f u hB hk hφ hf he hN
  obtain ⟨b, x, H⟩ := w490146 hF hB hk hφ hf he
  obtain ⟨Δ, hΔ, hloc⟩ := w456310 H.cofinite
  obtain ⟨hS, w795580⟩ := hloc.w553178 hΔ hk H.natDegree
  refine ⟨Δ, x, hS, w795580, H.point, fun y hy => H.v500185 hy, fun h => ⟨?_, H.v688826 hL.w998366 hS hloc hN⟩⟩
  rintro ⟨y, hy⟩
  obtain ⟨w245098, w700477⟩ := H.v905599 Δ y
  refine ⟨(hL.w998366 1 _ _ hS).2.2.1 _ _ w245098 fun z hz => (hy z hz).symm, fun β => ?_⟩
  obtain ⟨r, hr, M, hM⟩ := w700477 β
  exact ⟨r, hr, M, fun z hz => (hy z ⟨mem_univ _, hz.2⟩).symm ▸ hM z hz⟩

end w439130.w705092.w742786
