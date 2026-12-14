module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

open Matrix

theorem Matrix.w299480 {κ ι : Type*} [Fintype ι]
    (C : Matrix κ ι ℚ) {w : ι → ℝ} (hw : (C.map ((↑) : ℚ → ℝ)) *ᵥ w = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ w' : ι → ℚ, C *ᵥ w' = 0 ∧ ∀ i, |(w' i : ℝ) - w i| < ε := by
  classical
  set W : Submodule ℚ ℝ := Submodule.span ℚ (Set.range w) with hW
  have : Module.Finite ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range w)
  set e := Module.finBasis ℚ W
  set n := Module.finrank ℚ W
  have hmem : ∀ i, w i ∈ W := fun i => Submodule.subset_span (Set.mem_range_self i)
  set a : ι → Fin n → ℚ := fun i => e.repr ⟨w i, hmem i⟩ with ha
  have hwa : ∀ i, w i = ∑ j, (a i j : ℝ) * (e j : ℝ) := by
    intro i
    have h2 := congrArg Subtype.val (e.sum_repr ⟨w i, hmem i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [← h2]
    simp [ha, Rat.smul_def]
  have hli : LinearIndependent ℚ (fun j => (e j : ℝ)) :=
    e.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hcol : ∀ j, C *ᵥ (fun i => a i j) = 0 := by
    intro j
    funext r
    have hr := congrFun hw r
    simp only [mulVec, dotProduct, map_apply, Pi.zero_apply] at hr
    have hsum : ∑ j, (∑ i, C r i * a i j) • (e j : ℝ) = 0 := by
      rw [← hr]
      simp only [Rat.smul_def, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, hwa, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    exact Fintype.linearIndependent_iff.mp hli _ hsum j
  set S : ℝ := ∑ i, ∑ j, |(a i j : ℝ)| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  set δ : ℝ := ε / (S + 1) with hδ
  have w522544 : 0 < δ := div_pos hε (by linarith)
  have hq : ∀ j, ∃ q : ℚ, |(q : ℝ) - e j| < δ := by
    intro j
    obtain ⟨q, w094685, w423175⟩ := exists_rat_btwn (show (e j : ℝ) - δ < e j + δ by linarith)
    exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hq
  refine ⟨∑ j, q j • (fun i => a i j), ?_, fun i => ?_⟩
  · rw [Matrix.mulVec_sum]
    simp [Matrix.mulVec_smul, hcol]
  · have hw' : ((∑ j, q j • (fun i => a i j)) i : ℝ) - w i
        = ∑ j, (a i j : ℝ) * ((q j : ℝ) - e j) := by
      rw [hwa i]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hw']
    calc |∑ j, (a i j : ℝ) * ((q j : ℝ) - e j)|
        ≤ ∑ j, |(a i j : ℝ) * ((q j : ℝ) - e j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |(a i j : ℝ)| * δ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hq k).le (abs_nonneg _)
      _ = (∑ j, |(a i j : ℝ)|) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ S * δ := by
          refine mul_le_mul_of_nonneg_right ?_ w522544.le
          exact Finset.single_le_sum (f := fun i => ∑ j, |(a i j : ℝ)|)
            (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
      _ < (S + 1) * δ := by nlinarith
      _ = ε := by rw [hδ]; field_simp
