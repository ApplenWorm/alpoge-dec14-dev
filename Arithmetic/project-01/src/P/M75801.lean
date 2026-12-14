import P.M91223

noncomputable section
namespace w439130.V.w121505.w416015.w139989

namespace w792970

theorem w556165 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) (p : Prop) [Decidable p] :
    z.val (if p then (1 : K) else 0) = if p then 1 else 0 := by
  split_ifs
  · simp only [w439130.V.v294081.val, z.A.one_mem, ↓reduceDIte]
    exact z.φ.map_one
  · simp only [w439130.V.v294081.val, z.A.zero_mem, ↓reduceDIte]
    exact z.φ.map_zero

end w792970

theorem w934017 : w792970 := by
  intro F _ 𝒢 κ γ e y he hy
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨l, hl⟩ := hy i
  have h := congrFun hg l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row, Germ.w581994,
    Matrix.of_apply, Function.comp_apply, hl, 𝒢.dual, he.eq_iff, w792970.w556165] at h
  simpa [he.eq_iff, hi] using h

end w439130.V.w121505.w416015.w139989
