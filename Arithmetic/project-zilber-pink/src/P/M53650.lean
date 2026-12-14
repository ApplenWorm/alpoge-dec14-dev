import P.M26249
set_option autoImplicit false

noncomputable section
namespace w228282.w080348
open Matrix Complex w810138
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r G : ℕ}

def w732858 (g r : ℕ) : Matrix (Fin (g + r)) (Fin g) ℂ := (1 : w300491 (g + r)).submatrix (Equiv.refl _) (Fin.castAdd r)
theorem w205902 {κ : Type} (A : Matrix κ (Fin (g + r)) ℂ) : A * w732858 g r = A.submatrix id (Fin.castAdd r) :=
  mul_submatrix_one _ _ _
theorem w889367 (T : w300491 (g + r)) : (w732858 g r)ᵀ * T * w732858 g r = T.submatrix (Fin.castAdd r) (Fin.castAdd r) := by
  rw [w205902, ← transpose_transpose T, ← transpose_mul, w205902]; rfl
theorem w802059 : (w732858 g r)ᵀ * w732858 g r = 1 := by
  rw [← Matrix.mul_one (w732858 g r)ᵀ, w889367, submatrix_one _ (Fin.castAdd_injective _ _)]
theorem w044392 : (w732858 g r).map (starRingEnd ℂ) = w732858 g r := congrArg (submatrix · _ _) (map_one (v888293 (n := Fin (g + r))))
theorem w065145 (T : w300491 (g + r)) (Q : Matrix (w613553 (g + r)) (Fin (g + r)) ℂ)
    (h1 : ∀ a i, Q a (Fin.castAdd r i) = star (w073643 T a (Fin.castAdd r i)))
    (h2 : ∀ a j, Q a (Fin.natAdd g j) = (Pi.single (.inl (Fin.natAdd g j)) 1 : w613553 (g + r) → ℂ) a) :
    fromCols (w073643 T) Q = v099498 (w732858 g r * (w732858 g r)ᵀ) T := by
  have a : ∀ (A : w300491 (g + r)) i j, (A * (w732858 g r * (w732858 g r)ᵀ)) i (Fin.castAdd r j) = A i (Fin.castAdd r j) := fun A i j =>
    congrFun₂ ((w205902 (A * (w732858 g r * (w732858 g r)ᵀ))).symm.trans (Eq.trans (by rw [Matrix.mul_assoc, Matrix.mul_assoc, w802059, Matrix.mul_one]) (w205902 A))) i j
  have b : ∀ (A : w300491 (g + r)) i j, (A * (w732858 g r * (w732858 g r)ᵀ)) i (Fin.natAdd g j) = 0 := fun A i j => by
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (one_apply_ne (i := Fin.natAdd g j) (j := Fin.castAdd r k)
      (Fin.ne_of_val_ne (by simp; omega)))
  have a1 := a 1
  have w747348 := b 1
  rw [one_mul] at a1 w747348
  ext (i | i) (j | j)
  · rfl
  · induction j using Fin.addCases <;> simp [v099498, h1, h2, a, b, a1, w747348, w073643, Matrix.one_apply, Pi.single_apply]
  · rfl
  · induction j using Fin.addCases <;> simp [v099498, h1, h2, a1, w747348, w073643, Matrix.one_apply]
theorem w786551 {F : v460876 G ℂ} (h : F.det ≠ 0) : (-I • (F * fromBlocks (I • 1) 0 0 (-I • 1) * F⁻¹)) * F = F * v019152 := by
  rw [smul_mul_assoc, nonsing_inv_mul_cancel_right _ _ h.isUnit, ← mul_smul_comm, fromBlocks_smul]
  simp [smul_smul]

abbrev v083616 : v460876 G ℚ →+* v460876 G ℂ := (Rat.castHom ℂ).mapMatrix
abbrev v657442 (𝔨 : Lie G) : Submodule ℂ (v460876 G ℂ) := Submodule.span ℂ (v083616 '' (𝔨 : Set (v460876 G ℚ)))
theorem w133211 {𝔨 : Lie G} {A : v460876 G ℂ} (h : ∀ B ∈ 𝔨, A * v083616 B - v083616 B * A ∈ v657442 𝔨) : ∀ B ∈ v657442 𝔨, A * B - B * A ∈ v657442 𝔨 :=
  (Submodule.span_le (p := (v657442 𝔨).comap (LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A))).2 (Set.image_subset_iff.2 h)
theorem w113447 {𝔨 : Lie G} {A : v460876 G ℂ} (h : ∀ B ∈ 𝔨, A * v083616 B - v083616 B * A ∈ v657442 𝔨) : w161820 (-I • A) (v657442 𝔨) := by
  refine ⟨fun A a => w133211 fun B b => neg_sub (v083616 B * A) _ ▸ neg_mem (w133211 (fun C c => Submodule.subset_span
    ⟨_, 𝔨.lie_mem b c, by rw [Ring.lie_def, map_sub, map_mul, map_mul]⟩) A a), fun A a => ?_, fun B b => ?_⟩
  · induction a using Submodule.span_induction with
    | mem x h => obtain ⟨B, b, rfl⟩ := h; exact Submodule.subset_span ⟨B, b, by ext; simp⟩
    | zero => simp
    | add x y _ _ a b => exact (map_add v888293 x y).symm ▸ add_mem a b
    | smul c x _ a => exact (show v888293 (c • x) = starRingEnd ℂ c • v888293 x by ext; simp) ▸ Submodule.smul_mem _ _ a
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (w133211 h B b)
theorem w992341 (𝔨 : Lie G) (T : w300491 G) :
    Submodule.span ℂ ((fun A => w805591 T * v083616 A * w073643 T) '' (𝔨 : Set (v460876 G ℚ))) = (v657442 𝔨).map (ev T) := by
  rw [Submodule.map_span, Set.image_image]; rfl
theorem w782488 {𝔨 : Lie G} (h : ∀ A ∈ 𝔨, w238469 A) {T : w300491 G} (s : T.IsSymm) : ∀ Z ∈ (v657442 𝔨).map (ev T), Z.IsSymm := by
  rw [← w992341]
  refine (Submodule.span_le (p := LinearMap.eqLocus (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap .id)).2
    (Set.image_subset_iff.2 fun A a => ?_)
  have e : w805591 T = (w073643 T)ᵀ * J (Fin G) ℂ := by simp [w805591, w073643, J, transpose_fromRows, fromCols_mul_fromBlocks, s.eq]
  have := congrArg v083616 (h A a)
  rw [map_add, map_mul, map_mul, map_zero, show v083616 (J _ ℚ) = J _ ℂ by simp [J, fromBlocks_map, Matrix.map_neg],
    add_eq_zero_iff_neg_eq] at this
  change (w805591 T * v083616 A * w073643 T)ᵀ = w805591 T * v083616 A * w073643 T
  rw [e, Matrix.mul_assoc _ (J _ ℂ), transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, mul_neg,
    Matrix.mul_assoc]
  exact congrArg (_ * ·) (congrArg (· * w073643 T) this)

end w228282.w080348
