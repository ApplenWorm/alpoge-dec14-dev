module
public import P.M29259
public import P.M26107

@[expose] public section

noncomputable section

namespace w439130.w364882

open MvPolynomial Matrix Fintype

theorem w911142 {k σ μ ι : Type} [Field k] [Fintype ι] (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k)
    (M : Matrix μ ι (MvPolynomial σ k)) (x : ι → MvPolynomial σ k) :
    M.map ψ *ᵥ x = fun m => ψ ((M *ᵥ fun i => ψ.symm (x i)) m) := by
  funext m
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem w284270 : w355545 := by
  intro w118699 w157548 w934817 n β hβ g k μ ι _ _ _ _ A hsize w795580
  classical
  show w471040 A (β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3)
  obtain ⟨T, Δ, a, w647932, w779334, ha, hc, hdiag, w441061⟩ :=
    w934817 k (Fin (n + 1)) μ ι g A (by omega) w795580
  obtain ⟨ψ, hψ, w941967⟩ := w118699 k n Δ w647932
  refine w471040.v529181 ψ hψ ?_
  have hmul : a.map ψ * A.map ψ = (a * A).map ψ := (Matrix.map_mul).symm
  refine w257225 w157548 hβ (A.map ψ) (by omega) T (ψ Δ) (a.map ψ) ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [hψ]
  · rw [hψ]; exact w779334
  · intro i m; rw [Matrix.map_apply, hψ]; exact ha i m
  · intro i j; rw [hmul, Matrix.map_apply, hψ]; exact hc i j
  · intro i j; rw [hmul, Matrix.map_apply, hdiag]; split_ifs <;> simp
  · intro x hx
    rw [hmul, w911142] at hx
    have h1 : (a * A) *ᵥ (fun i => ψ.symm (x i)) = 0 := by
      funext m
      have := congrFun hx m
      simpa using this
    rw [w911142, w441061 _ h1]
    funext m
    simp

end w439130.w364882
