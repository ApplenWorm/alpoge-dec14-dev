import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w756139

theorem w078246 {K : Type} [Field K] (n : ℕ) (f : K) (g : K[X]) (hdvd : g ∣ X ^ n - C f) :
    (AdjoinRoot.root g) ^ n = algebraMap K (AdjoinRoot g) f := by
  have h0 : aeval (AdjoinRoot.root g) (X ^ n - C f) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  simpa [sub_eq_zero] using h0

theorem v596929 {K : Type} [Field K] (n : ℕ) (f : K) (hn : 0 < n) (hf : w703637 n f)
    (g : K[X]) (hg : Irreducible g) (hdvd : g ∣ X ^ n - C f) :
    finrank K (AdjoinRoot g) = n := by
  have := Fact.mk hg
  have hg0 : g ≠ 0 := hg.ne_zero
  have : FiniteDimensional K (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
  have hle : finrank K (AdjoinRoot g) ≤ n := by
    rw [(AdjoinRoot.powerBasis hg0).finrank, AdjoinRoot.powerBasis_dim]
    have h := natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero hn f)
    rwa [natDegree_X_pow_sub_C] at h
  have hpos : 0 < finrank K (AdjoinRoot g) := Module.finrank_pos
  by_contra w713276
  apply hf _ (Algebra.norm K (AdjoinRoot.root g)) hpos (lt_of_le_of_ne hle w713276)
  rw [mul_comm 2 n, pow_mul, ← map_pow, w078246 n f g hdvd, Algebra.norm_algebraMap]
  ring

end w756139

theorem w756139 : w466856 := by
  intro K _ n f hn hf
  have w713276 : (X ^ n - C f : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hn f
  have w247376 : ¬ IsUnit (X ^ n - C f : K[X]) := by
    intro hu
    have h := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_pow_sub_C] at h
    omega
  obtain ⟨g, hg, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor w247376 w713276
  have := Fact.mk hg
  exact ⟨AdjoinRoot g, inferInstance, inferInstance, AdjoinRoot.root g,
    w756139.w078246 n f g hdvd, IntermediateField.adjoin_root_eq_top g,
    w756139.v596929 n f hn hf g hg hdvd⟩

end w439130.w705092.w113691
