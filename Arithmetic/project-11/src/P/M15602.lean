import P.M97494

section

noncomputable section
namespace w403962.w820376.w552837
open Polynomial

namespace w360487

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem w824964 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    w254519 n (g.map (φ : R →+* S)) = (w254519 n g).map (φ : R →+* S) := by
  ext i
  simp [w254519, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]

theorem w433557 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    w573890 n (g.map (φ : R →+* S)) = (w573890 n g).map φ := by
  ext i j
  simp only [w573890, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem w938730 (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal,
      Matrix.map_apply, Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm

theorem w579950 (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    w364608 n k (g.map (φ : R →+* S)) = (w364608 n k g).map (φ : R →+* S) := by
  rw [w364608, w364608, w824964, w433557, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact w938730 (φ : R →+* S) _ _

theorem w366941 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    v446644 n (g.map (φ : R →+* S)) = (v446644 n g).map φ := by
  induction n generalizing g with
  | zero => simp [v446644]
  | succ n ih =>
    simp only [v446644, List.map_append, List.map_map, List.map_flatMap, w824964, ih,
      w579950]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]

theorem w200198 (n : ℕ) (g : R[X]) : (v446644 n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [v446644]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (v446644 n q).length = m := fun q => by have := ih q; omega
    simp only [v446644, List.length_append, List.length_map, List.length_range,
      List.length_flatMap, h, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring

theorem w762552 (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    v622635 (φ ∘ t) = (v622635 t).map (φ : R →+* S) := by
  simp [v622635, Polynomial.map_add, Polynomial.map_sum]

theorem w902744 (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    w488361 (φ ∘ t) = (w488361 t).map φ := by
  have h2 : (-1) ^ d * (v622635 (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (v622635 t).comp (1 - X)).map (φ : R →+* S) := by
    simp [w762552, Polynomial.map_mul, Polynomial.map_comp]
  rw [w488361, w488361, h2, w762552, w366941, w366941, List.map_append]

theorem w375341 {d : ℕ} (t : Fin d → R) : (w488361 t).length ≤
    2 * (d + 1).factorial := by
  have h1 := w200198 d (v622635 t)
  have h2 := w200198 d ((-1) ^ d * (v622635 t).comp (1 - X))
  rw [w488361, List.length_append]
  omega

end w360487
end w403962.w820376.w552837
