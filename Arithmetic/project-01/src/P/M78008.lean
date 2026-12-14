module
public import P.M53833
public import P.M24649
public import P.M50379

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494
open Dual Matrix Complex
open scoped NNReal

namespace w913602

variable {g : ℕ}

abbrev v940944 {α : Type} [Zero α] (τ : Matrix (Fin g) (Fin g) α) : Matrix (Fin (g + g)) (Fin (g + g)) α :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ 0 0 τ)

theorem w133949 {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef) : (fromBlocks A 0 0 A).PosDef := by
  rw [posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨IsHermitian.fromBlocks hA.1 (by simp) hA.1, fun x hx => ?_⟩
  have hnn : ∀ y, 0 ≤ y ⬝ᵥ (A *ᵥ y) := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · simpa using (hA.2 hy).le
  have hx' : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := (Sum.elim_comp_inl_inr x).symm
  rw [hx', fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, zero_add, star_trivial, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim]
  by_cases h1 : x ∘ Sum.inl = 0
  · have h2 : x ∘ Sum.inr ≠ 0 := fun h2 => hx (by
      rw [hx', h1, h2]
      ext i
      cases i <;> rfl)
    have := hA.2 h2
    simp only [star_trivial] at this
    linarith [hnn (x ∘ Sum.inl)]
  · have := hA.2 h1
    simp only [star_trivial] at this
    linarith [hnn (x ∘ Sum.inr)]

theorem w119688 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) : w137641 (v940944 τ) := by
  refine ⟨?_, ?_⟩
  · show (v940944 τ)ᵀ = v940944 τ
    rw [transpose_reindex, fromBlocks_transpose, hτ.1.eq, transpose_zero]
  · have w428092 : (v940944 τ).map Complex.im = v940944 (τ.map Complex.im) := by
      ext i j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [Matrix.map_apply, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Complex.zero_im]
    rw [w428092]
    exact (w133949 hτ.2).submatrix finSumFinEquiv.symm.injective

theorem w765314 (τ : Matrix (Fin g) (Fin g) ℂ) (z₁ z₂ : Fin g → ℂ) (u₁ w188269 : Fin g → ℝ) :
    w745677 (v940944 τ) (Fin.append z₁ z₂) (Fin.append u₁ w188269) = w745677 τ z₁ u₁ * w745677 τ z₂ w188269 := by
  simp only [w745677, ← Complex.exp_add]
  congr 1
  simp only [dotProduct, mulVec, Fin.sum_univ_add, Fin.append_left, Fin.append_right, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  ring

theorem w900512 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (M : ℕ) (z₁ z₂ : Fin g → ℂ)
    (c : w935068 (g + g) M) :
    w304546 M (v940944 τ) (Fin.append z₁ z₂) c =
      w304546 M τ z₁ (c.1 ∘ Fin.castAdd g, c.2 ∘ Fin.castAdd g) *
        w304546 M τ z₂ (c.1 ∘ Fin.natAdd g, c.2 ∘ Fin.natAdd g) := by
  simp only [w639509, w970752, w909634]
  rw [tsum_mul_tsum_of_summable_norm (w153136 0 hτ _ _) (w153136 0 hτ _ _),
    ← (Fin.appendEquiv g g).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [w223043, Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [← w765314]
  congr 1 <;> funext j <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right, Function.comp_apply]

theorem w129666 (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin (g + g) ⊕ Fin (g + g) → ℚ) :
    w443008 (v940944 τ) q = Fin.append (w443008 τ (Sum.elim (fun j => q (.inl (Fin.castAdd g j)))
            fun j => q (.inr (Fin.castAdd g j))))
      (w443008 τ (Sum.elim (fun j => q (.inl (Fin.natAdd g j))) fun j => q (.inr (Fin.natAdd g j)))) := by
  funext i
  simp only [w443008, fromCols_mulVec, one_mulVec, Pi.add_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, mulVec,
      dotProduct, Fin.sum_univ_add, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]

end w913602

open w913602 in
public theorem w285684 : w663335 := by
  intro _ inst g τ hτ
  refine ⟨w119688 hτ.1, fun M q hM => ?_⟩
  obtain ⟨y₁, κ₁, h₁⟩ := hτ.2 M (Sum.elim (fun j => q (.inl (Fin.castAdd g j))) fun j => q (.inr (Fin.castAdd g j))) hM
  obtain ⟨y₂, κ₂, h₂⟩ := hτ.2 M (Sum.elim (fun j => q (.inl (Fin.natAdd g j))) fun j => q (.inr (Fin.natAdd g j))) hM
  refine ⟨fun c => y₁ (c.1 ∘ Fin.castAdd g, c.2 ∘ Fin.castAdd g) * y₂ (c.1 ∘ Fin.natAdd g, c.2 ∘ Fin.natAdd g),
    κ₁ * κ₂, ?_⟩
  funext c
  rw [w129666, w900512 hτ.1]
  have e₁ := congrFun h₁ (c.1 ∘ Fin.castAdd g, c.2 ∘ Fin.castAdd g)
  have e₂ := congrFun h₂ (c.1 ∘ Fin.natAdd g, c.2 ∘ Fin.natAdd g)
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at e₁ e₂ ⊢
  rw [e₁, e₂, map_mul]
  ring

end w439130.w611278.w561494
