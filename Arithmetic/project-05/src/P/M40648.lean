module
public import P.M30440

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

variable {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}

theorem w078076.v078602 {m : Type} (s : Finset m) {f : m → MvPowerSeries T F}
    (hf : ∀ i ∈ s, w078076 x w (f i)) : w078076 x w (∑ i ∈ s, f i) :=
  Subalgebra.sum_mem (w787058 x w) hf

variable {m : Type} [Fintype m] [DecidableEq m] {M : Matrix m m (MvPowerSeries T F)}

private theorem w017960 (hM : ∀ i j, w078076 x w (M i j)) :
    ∃ N : Matrix m m (w787058 x w),
      (w787058 x w).val.toRingHom.mapMatrix N = M :=
  ⟨fun i j => ⟨M i j, hM i j⟩, rfl⟩

theorem w078076.det (hM : ∀ i j, w078076 x w (M i j)) : w078076 x w M.det := by
  obtain ⟨N, rfl⟩ := w017960 hM
  rw [← RingHom.map_det]
  exact N.det.2

theorem w248463 (h : MvPowerSeries.constantCoeff M.det ≠ 0) :
    IsUnit M.det :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

theorem w078076.v169145 (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hM : ∀ i j, w078076 x w (M i j)) (h : MvPowerSeries.constantCoeff M.det ≠ 0) (i j : m) :
    w078076 x w (M⁻¹ i j) := by
  have hinv : Ring.inverse M.det = M.det⁻¹ := by
    rw [← mul_one (Ring.inverse M.det), ← MvPowerSeries.mul_inv_cancel _ h, ← mul_assoc,
      Ring.inverse_mul_cancel _ (w248463 h), one_mul]
  have hadj : w078076 x w (M.adjugate i j) := by
    obtain ⟨N, rfl⟩ := w017960 hM
    rw [← RingHom.map_adjugate]
    exact (N.adjugate i j).2
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hinv]
  exact ((w078076.det hM).v308409 hw0 h).mul hadj

end w387988.w607049
