module
public import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892.w736963
open Pointwise

theorem w986241 (S : w192698) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.v294081 K} {H : AddSubgroup (S.G.v294081 S.E)} (hH : H ≤ S.w885065 P)
    (w157548 : v140306 H) {R : ℕ} (hR : R ≠ 0) : H ≤ S.w885065 (R • P) := by
  obtain ⟨K₀, P₀, hgen, rfl⟩ := S.w057218 P
  intro s hs
  obtain ⟨s', w747555, rfl⟩ := w157548 R hR s hs
  have w607090 : s' ∈ S.w885065 P₀ := by
    have h := hH w747555
    rwa [w192698.w885065, S.w052213] at h
  obtain ⟨τ, hτ⟩ := w192698.v129616.w428862 S hgen
  have key : S.G.map S.homogeneous ((τ (.ofAdd ⟨s', w607090⟩) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (R • P₀) =
      R • P₀ + S.const K₀ (R • s') := by
    rw [map_nsmul, hτ, nsmul_add, map_nsmul]
  rw [w192698.w885065, AddAction.mem_stabilizer_iff, ← map_nsmul, S.w052213,
    ← w192698.w686111.w149171, ← key, S.w052213]

end w387988.w430892.w736963
