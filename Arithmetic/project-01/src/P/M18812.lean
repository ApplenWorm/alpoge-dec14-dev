module
public import P.M23174
public import P.M10065

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w571622

open MvPolynomial Matrix

theorem w238126 {g : ℕ} {ε : Type} (h : ε → Fin g → ℂ) (Λ : Matrix (Fin g) (Fin g) ℂ)
    (E : Fin g → ε) (hΛ : IsUnit Λ.det) (j : Fin g) :
    ∑ j', C (h (E j') j) * (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j' X).det =
      C (Matrix.of fun i => h (E i) ᵥ* Λ).det * ∑ l, C (Λ⁻¹ l j) * (X l : MvPolynomial (Fin g) ℂ) := by
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i => h (E i) ᵥ* Λ with w948971
  set w751243 : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := A.map C with w539986
  set w483687 : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Λ.map C with w646187
  set w409610 : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Λ⁻¹.map C with w021900
  set Hc : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Matrix.of fun i l => C (h (E i) l) with w069535
  have hA : w751243 = Hc * w483687 := by
    ext a l
    simp [w539986, w948971, w069535, w646187, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  set cof : Fin g → MvPolynomial (Fin g) ℂ := fun j' => (w751243.updateRow j' X).det with w473490
  have w652731 : cramer w751243ᵀ X = cof := by
    funext j'
    rw [cramer_apply, updateCol_transpose, det_transpose]
  have key := mulVec_cramer w751243ᵀ X
  rw [w652731, det_transpose] at key
  have hinv : w409610ᵀ * w483687ᵀ = 1 := by
    rw [← transpose_mul, w021900, w646187, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hΛ,
      Matrix.map_one _ (map_zero C) (map_one C), transpose_one]
  have h1 : Hcᵀ *ᵥ cof = w751243.det • (w409610ᵀ *ᵥ X) := by
    have h2 := congrArg (fun v => w409610ᵀ *ᵥ v) key
    simp only [hA, transpose_mul, mulVec_mulVec, ← Matrix.mul_assoc, hinv, Matrix.one_mul, mulVec_smul] at h2
    rw [hA]
    exact h2
  have h3 := congrFun h1 j
  simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul, w069535, w021900, Matrix.of_apply,
    Matrix.map_apply] at h3
  rw [RingHom.map_det]
  exact h3

theorem w870787 : w024956 := by
  intro g s D ε _ _ h Λ E Ψ hΛ hΨ
  rw [← AlgHom.comp_apply, comp_aeval]
  have w329077 : ∀ q : Fin s × Fin g, aeval (fun p : Fin s × ε => ∑ j, if E j = p.2 then
      rename (fun l => (p.1, l)) (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j X).det else 0)
        (∑ e, C (h e q.2) * X (q.1, e)) =
      C (Matrix.of fun i => h (E i) ᵥ* Λ).det * ∑ l, C (Λ⁻¹ l q.2) * X (q.1, l) := by
    intro q
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h1 := congrArg (rename fun l => (q.1, l)) (w238126 h Λ E hΛ q.2)
    simp only [map_sum, map_mul, rename_C, rename_X, Finset.mul_sum] at h1
    exact h1
  simp_rw [w329077]
  rw [w439130.w056416.w276690 hΨ, ← map_pow]

end w439130.w611278.w960669.w571622
