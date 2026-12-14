module
public import P.M50379

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private theorem w209679 (U : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℝ) :
    (fun j => ((U.map ((↑) : ℤ → ℝ) *ᵥ u) j : ℂ)) = U.map ((↑) : ℤ → ℂ) *ᵥ fun j => (u j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private theorem w656771 {U V : Matrix (Fin g) (Fin g) ℤ} (h : U * V = 1) (R : Type*) [Ring R] :
    U.map ((↑) : ℤ → R) * V.map ((↑) : ℤ → R) = 1 := by
  have := congrArg (fun M => M.map (Int.castRingHom R)) h
  simp only [Matrix.map_mul] at this
  simpa using this

private theorem w021500 {U V : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) :
    w745677 ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) z u =
      w745677 τ ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) (U.map ((↑) : ℤ → ℝ) *ᵥ u) := by
  have hV := w656771 hVU ℂ
  simp only [w745677, w209679]
  set w : Fin g → ℂ := fun j => (u j : ℂ)
  have hq : w ⬝ᵥ ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) *ᵥ w =
      (U.map ((↑) : ℤ → ℂ) *ᵥ w) ⬝ᵥ τ *ᵥ (U.map ((↑) : ℤ → ℂ) *ᵥ w) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hl : w ⬝ᵥ z = (U.map ((↑) : ℤ → ℂ) *ᵥ w) ⬝ᵥ (V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hV, one_mulVec]
  rw [hq, hl]

private def w499484 {U V : Matrix (Fin g) (Fin g) ℤ} (hUV : U * V = 1) (hVU : V * U = 1) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := U *ᵥ n
  invFun m := V *ᵥ m
  left_inv n := by simp [mulVec_mulVec, hVU]
  right_inv m := by simp [mulVec_mulVec, hUV]

private theorem w168221 (U : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) (a : Fin g → ℝ) :
    (fun j => ((U *ᵥ n) j : ℝ) + (U.map ((↑) : ℤ → ℝ) *ᵥ a) j) =
      U.map ((↑) : ℤ → ℝ) *ᵥ fun j => (n j : ℝ) + a j := by
  funext j
  simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

theorem w835598 {U V : Matrix (Fin g) (Fin g) ℤ} (hUV : U * V = 1) (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (a : Fin g → ℝ) (z : Fin g → ℂ) :
    w909634 0 ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) a z =
      w909634 0 τ (U.map ((↑) : ℤ → ℝ) *ᵥ a) ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) := by
  simp only [w909634]
  conv_rhs => rw [← (w499484 hUV hVU).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [w499484, Equiv.coe_fn_mk, w223043, Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [w168221, w021500 hVU]

theorem w423096 {U V : Matrix (Fin g) (Fin g) ℤ} (hUV : U * V = 1) (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (a : Fin g → ℝ) (z : Fin g → ℂ) (j : Fin g) :
    w909634 {j} ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) a z =
      ∑ k, (V j k : ℂ) * w909634 {k} τ (U.map ((↑) : ℤ → ℝ) *ᵥ a) ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) := by
  have hs : ∀ k ∈ Finset.univ, Summable fun m : Fin g → ℤ => (V j k : ℂ) *
      (w223043 {k} (fun i => m i + (U.map ((↑) : ℤ → ℝ) *ᵥ a) i) *
        w745677 τ ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) fun i => m i + (U.map ((↑) : ℤ → ℝ) *ᵥ a) i) :=
    fun k _ => ((w153136 {k} hτ _ _).of_norm).mul_left _
  simp only [w909634]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  conv_rhs => rw [← (w499484 hUV hVU).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [w499484, Equiv.coe_fn_mk]
  rw [w168221, w021500 hVU]
  set u : Fin g → ℝ := fun i => (n i : ℝ) + a i
  have hu : u j = ∑ k, (V j k : ℝ) * (U.map ((↑) : ℤ → ℝ) *ᵥ u) k := by
    have h := congrFun (mulVec_mulVec u (V.map ((↑) : ℤ → ℝ)) (U.map ((↑) : ℤ → ℝ))) j
    rw [w656771 hVU ℝ, one_mulVec] at h
    rw [← h]
    simp [mulVec, dotProduct]
  simp only [w223043, Multiset.map_singleton, Multiset.prod_singleton, ← mul_assoc, ← Finset.sum_mul]
  rw [hu]
  push_cast
  rfl

end w439130.w611278
