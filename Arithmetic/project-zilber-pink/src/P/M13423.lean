import P.M57893

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.L
open Matrix Module

theorem w008870 {n : ℕ} {L L' : w148367 n} {g g' : w427199 n ℝ} (e : g * g' = 1) (h : ∀ x, g * ad L ℝ x = ad L' ℝ (g *ᵥ x) * g)
    {x : w295602 n ℝ} (a : g *ᵥ x ∈ w715738 L') : x ∈ w715738 L := by
  have e' := mul_eq_one_comm.1 e
  have k : gᵀ * w825663 L' ℝ * g = w825663 L ℝ := w307637 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, w891079, w891079, ← mul_one (_ * _), ← e,
      ← mul_assoc, trace_mul_comm, mul_assoc, ← h, ← mul_assoc _ g, ← h, mul_assoc g, ← mul_assoc g', e', one_mul]
  have p := fun m => (SemiconjBy.pow_right (h x) m).eq
  have u : IsUnit g := ⟨⟨g, g', e, e'⟩, rfl⟩
  refine ⟨u.mul_left_cancel (by rw [p, a.1, mul_neg, h, neg_mul]), ?_⟩
  convert a.2.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 u) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← k]
  simp only [mul_neg, neg_mul, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, p, mul_one, one_mul]

variable {D D' : w063846} {α : Matrix (Fin D'.n) (Fin D.n) ℚ}
theorem w381899 (h : D.Hom D' α) (x : w295602 D.n ℝ) : w343542 α * ad D.L ℝ x = ad D'.L ℝ (w343542 α *ᵥ x) * w343542 α := by
  induction (w889875 : x ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    rw [w506176, w691207, w691207, ← w932100, h.1, w932100]
  | zero => simp [w611040]
  | add x z _ _ a b => rw [mulVec_add, w512220, w512220, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => rw [mulVec_smul, w758509, w758509, Matrix.mul_smul, Matrix.smul_mul, a]
theorem w984431 (h : D.v463352 D' α) : Function.Bijective (w343542 α).mulVec ∧ D'.X ⊆ (w343542 α).mulVec '' D.X := by
  have k := w381899 h.2.2
  obtain ⟨⟨n, L, y, hy⟩, n', L', y', hy'⟩ := D, D'
  obtain ⟨h1, rfl : n = n', -, h2⟩ := h
  obtain ⟨u, hu⟩ := (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h1.trans (finrank_fin_fun ℚ).symm)))).map (Rat.castHom ℝ).mapMatrix
  replace hu : w343542 α = u.1 := hu.symm
  replace h2 : w343542 α *ᵥ y ∈ v202846 L' y' := h2 y (mem_connectedComponentIn hy)
  rw [hu] at k h2 ⊢
  have e : ∀ x, u.1 *ᵥ u⁻¹.1 *ᵥ x = x := fun x => by rw [mulVec_mulVec, u.mul_inv, one_mulVec]
  exact ⟨⟨mulVec_injective_iff_isUnit.2 u.isUnit, mulVec_surjective_iff_isUnit.2 u.isUnit⟩, fun x a =>
    ⟨_, (isPreconnected_connectedComponentIn.image (u⁻¹.1 *ᵥ ·) (continuous_const.matrix_mulVec
      continuous_id).continuousOn).subset_connectedComponentIn (F := w715738 L) ⟨_, h2, (mulVec_mulVec _ _ _).trans (by
        rw [u.inv_mul, one_mulVec])⟩ (Set.image_subset_iff.2 fun z b => w008870 u.mul_inv k
          ((e z).symm ▸ connectedComponentIn_subset _ _ b :)) ⟨x, a, rfl⟩, e x⟩⟩

theorem w748808 : F.w997614 := by
  intro D D' α U y h hU
  obtain ⟨⟨inj, w020667⟩, on⟩ := w984431 h
  have k : ∀ x z, w343542 α *ᵥ ad D.L ℝ x *ᵥ z = ad D'.L ℝ (w343542 α *ᵥ x) *ᵥ w343542 α *ᵥ z := fun x z => by
    rw [mulVec_mulVec, w381899 h.2.2, mulVec_mulVec]
  have k' : ∀ x z, α *ᵥ ad D.L ℚ x *ᵥ z = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ z := fun x z => by
    rw [mulVec_mulVec, h.2.2.1, mulVec_mulVec]
  have s1 : ∀ U, D.Sub U → D'.Sub (U.map α.mulVecLin) := by
    rintro U a _ ⟨x, b, rfl⟩ _ ⟨z, c, rfl⟩
    exact ⟨_, a x b z c, k' x z⟩
  have s2 : ∀ U, D'.Sub U → D.Sub (U.comap α.mulVecLin) := fun U a x b z c =>
    (congrArg (· ∈ U) (k' x z)).mpr (a _ b _ c)
  have m : ∀ U x, w343542 α *ᵥ x ∈ w398963 (Submodule.map α.mulVecLin U) ↔ x ∈ w398963 U := fun U x => by
    rw [w211200]
    exact ⟨fun ⟨z, a, b⟩ => inj b ▸ a, fun a => ⟨x, a, rfl⟩⟩
  have p : w398963 (U.map α.mulVecLin) ⊓ D'.pp (w343542 α *ᵥ y) = (w398963 U ⊓ D.pp y).map (w343542 α).mulVecLin := by
    rw [Submodule.map_inf _ inj, w211200]
    refine congrArg _ (le_antisymm ?_ ?_)
    · rintro _ ⟨z, rfl⟩
      obtain ⟨z, rfl⟩ := w020667 z
      exact ⟨_, ⟨z, rfl⟩, k y z⟩
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨_, (k y z).symm⟩
  have N : D'.w496948 (U.map α.mulVecLin) (w343542 α *ᵥ y) := ⟨h.2.2.2 y hU.1, s1 U hU.2.1, by
    rintro _ ⟨x, a, rfl⟩
    rw [mulVecLin_apply, ← w506176, ← k, m]
    exact hU.2.2 x a⟩
  refine ⟨N, Set.Subset.antisymm ?_ fun x a => ?_, by
    rw [w063846.w457948, p, ← (Submodule.equivMapOfInjective (w343542 α).mulVecLin inj _).finrank_eq, w063846.w457948],
    le_antisymm (sInf_le ⟨s1 _ (w958473 hU.1).2.1, (m _ _).2 (w958473 hU.1).2.2⟩) (Submodule.map_le_iff_le_comap.2
      (sInf_le ⟨s2 _ (w958473 N.1).2.1, w034229.2 (w958473 N.1).2.2⟩)), fun t => ⟨N, fun U' a b =>
        Submodule.map_le_iff_le_comap.2 (t.2 _ (s2 _ a) fun x c => w034229.2 (b (p.ge ⟨x, c, rfl⟩)))⟩⟩
  · rintro _ ⟨x, a, rfl⟩
    exact ⟨h.2.2.2 x a.1, mulVec_sub (w343542 α) x y ▸ (m _ _).2 a.2⟩
  · obtain ⟨x, b, rfl⟩ := on a.1
    exact ⟨x, ⟨b, (m _ _).1 ((mulVec_sub (w343542 α) x y).symm ▸ a.2)⟩, rfl⟩

end w581521.L
