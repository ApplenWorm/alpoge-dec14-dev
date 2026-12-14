module
public import P.M10891

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961

theorem w372591 {O K : Type} [CommRing O] [Field K] (φ : O →+* K) {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) (q e : ℕ) :
    w904492.w194193 (g.map φ) q e = (w904492.trunc O q e * w904492.w741098 g.adjugate e).map φ := by
  have hinv : (w904492.w741098 (g.map φ) e)⁻¹ = (w904492.w741098 g.adjugate e).map φ := by
    apply Matrix.inv_eq_right_inv
    rw [← w904492.w902598, ← Matrix.map_mul, ← w904492.w582074, Matrix.adjugate_mul, hg, one_smul,
      w904492.w593872, Matrix.map_one φ φ.map_zero φ.map_one]
  unfold w904492.w194193
  rw [hinv, Matrix.map_mul]
  congr 1
  ext i j
  simp [w904492.trunc, apply_ite φ]

theorem w548158 {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) (q e : ℕ) :
    w904492.w194193 (toF (𝔽 := 𝔽) g) q e = toF (w904492.trunc O q e * w904492.w741098 g.adjugate e) := w372591 (algebraMap O 𝔽) hg q e

theorem w014713 {O K : Type} [CommRing O] [Field K] (φ : O →+* K) (u : O) :
    (!![1, -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map φ = w904492.w004295 ((φ u : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w904492.w004295, OnePoint.elim_some]

theorem w075128 {K : Type} [Field K] :
    w904492.w004295 (OnePoint.infty : OnePoint K) = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w904492.w004295, OnePoint.elim_infty]

end w883580.Field
