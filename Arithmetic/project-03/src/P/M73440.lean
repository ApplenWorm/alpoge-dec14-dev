module
public import P.M55297

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v625783
open Polynomial NumberField IsDedekindDomain w439130.One w439130.w966260.Core w439130.w966260.w930355

private theorem w950096 (w745081 : w535821) {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) :
    v739766 x₀ (0 : Fin d → ℚ) = 0 := by
  have h := w745081 F d x₀ 1 0 0
  simp only [one_smul, add_zero, Rat.cast_one, one_mul] at h
  simpa using h

private theorem w424779 (w745081 : w535821) {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F)
    {ι : Type} (t : Finset ι) (c : ι → ℚ) (u : ι → Fin d → ℚ) :
    v739766 x₀ (∑ b ∈ t, c b • u b) = ∑ b ∈ t, (c b : F) * v739766 x₀ (u b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w950096 w745081 x₀
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, w745081 F d x₀ (c a) (u a), ih]

private theorem w833985 {s d : ℕ} (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ) (a : Fin s) :
    (C * v) a = ∑ b, C a b • v b := by
  funext l
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem w450065 (w745081 : w535821) {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    {d s : ℕ} (x₀ : F) (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ) :
    w506582 x₀ ψ (C * v) = (Rat.castHom L).mapMatrix C * w506582 x₀ ψ v := by
  ext a a'
  rw [Matrix.mul_apply]
  simp only [w506582, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom]
  rw [w833985, w424779 w745081 x₀ Finset.univ (C a) (fun b => v b), map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_mul, map_ratCast]

theorem w894129 : w836124 := by
  intro w745081 F L _ _ _ _ d s x₀ ψ C v
  rw [w450065 w745081, Matrix.det_mul, ← RingHom.map_det, Rat.coe_castHom]

end w439130.v262029.w988133.v625783
