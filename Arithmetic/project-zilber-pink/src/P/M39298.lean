module
public import P.M03944

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace w883580.Field
open w357961

section w406757
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

omit [DecidableEq D] in
theorem w305316 (σ : L ≃ₐ[ℚ] L) (x : L) (a : D) :
    b.repr (σ x) a = ∑ c, w660200 b σ a c * b.repr x c := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [DecidableEq D] in
theorem w209725 (y z : L) (a : D) : b.repr (y * z) a = ∑ c, b.repr (y * b c) a * b.repr z c := by
  conv_lhs => rw [← b.sum_repr z]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [Fintype D] in
theorem w210529 : w660200 b (1 : L ≃ₐ[ℚ] L) = 1 := by
  ext a c
  simp [w660200, Matrix.one_apply, Finsupp.single_apply, eq_comm]

omit [DecidableEq D] in
theorem w710429 (σ τ : L ≃ₐ[ℚ] L) : w660200 b (σ * τ) = w660200 b σ * w660200 b τ := by
  ext a c
  rw [Matrix.mul_apply]
  exact w305316 b σ (τ (b c)) a

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem w145260 : (1 : Matrix κ κ ℚ) ⊗ₖ w660200 b (1 : L ≃ₐ[ℚ] L) = 1 := by
  rw [w210529, Matrix.one_kronecker_one]

omit [DecidableEq D] in
theorem w616388 (σ τ : L ≃ₐ[ℚ] L) :
    (1 : Matrix κ κ ℚ) ⊗ₖ w660200 b (σ * τ) =
      ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b τ) := by
  rw [w710429, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem w625865 (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ⁻¹) = 1 := by
  rw [← w616388, mul_inv_cancel, w145260]

theorem w591641 (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ⁻¹) * ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ) = 1 := by
  rw [← w616388, inv_mul_cancel, w145260]

omit [DecidableEq D] in
theorem w366241 (σ : L ≃ₐ[ℚ] L) (t : Matrix κ' κ L) :
    ((1 : Matrix κ' κ' ℚ) ⊗ₖ w660200 b σ) * v675756 b t = v675756 b (t.map σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [v675756, Matrix.map_apply]
  rw [← w305316, map_mul, w209725]
  rfl

omit [Fintype κ] in
theorem w347489 (σ : L ≃ₐ[ℚ] L) (a : L) :
    (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)).map σ = a • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

end w406757

section w710469
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem w442509 {M : v747052.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    X.map ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ) = X.v663963 ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ⁻¹) :=
  v747052.Sub.w922803 (w625865 b σ) (w591641 b σ) X

theorem w115272 {M : w322504.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    w322504.w553964 (X.map ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ)) = w322504.w553964 X := by
  have h0 : (⊥ : M.Sub (κ × D)).v663963 ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ) = ⊥ := by
    rw [← v747052.Sub.w922803 (w591641 b σ) (w625865 b σ), v747052.Sub.v985778]
  rw [w322504.w361357 ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ) X, h0, inf_bot_eq, w322504.w629957, add_zero]

end w710469

theorem w493996.w407196 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : v746865} (w613781 : w493996 L b A) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : w613781.W.M.Sub κ) :
    ∃ S', w613781.e κ S' = (w613781.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ) := by
  refine w613781.w100757 _ ?_
  intro a
  calc ((w613781.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ)).map (v675756 b (a • (1 : Matrix κ κ L)))
      = ((w613781.e κ S).map (v675756 b (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)))).map ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ) := by
        rw [v747052.Sub.v708928, v747052.Sub.v708928, w366241, w347489]
    _ ≤ (w613781.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ) := v747052.Sub.v146988 _ (w613781.w975706 S _)

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ]

theorem w024059 (S : h.W.M.Sub κ) : h.w670872 1 κ S = S :=
  h.e_inj κ (by rw [h.w136030, w145260, v747052.Sub.v117787])

theorem w394082 (σ τ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : h.w670872 (σ * τ) κ S = h.w670872 σ κ (h.w670872 τ κ S) :=
  h.e_inj κ (by simp only [h.w136030, w616388, v747052.Sub.v708928])

theorem w188391 (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.w670872 σ κ (S ⊔ S') = h.w670872 σ κ S ⊔ h.w670872 σ κ S' :=
  h.e_inj κ (by simp only [h.w136030, map_sup, v747052.Sub.v732127])

theorem w233497 (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.w670872 σ κ (S ⊓ S') = h.w670872 σ κ S ⊓ h.w670872 σ κ S' :=
  h.e_inj κ (by simp only [h.w136030, map_inf, w442509, v747052.Sub.v584414])

theorem w497593 (σ : L ≃ₐ[ℚ] L) {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.w670872 σ κ S ≤ h.w670872 σ κ S' := by
  have hsup := h.w188391 σ S S'
  rw [sup_eq_right.mpr hS] at hsup
  exact sup_eq_right.mp hsup.symm

theorem w816947 (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : w322504.w553964 (h.w670872 σ κ S) = w322504.w553964 S := by
  have hD : (Fintype.card h.D : ℝ) ≠ 0 := by
    have := h.b.index_nonempty
    exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hD
  rw [← h.w878645, ← h.w878645, h.w136030, w115272]

theorem w254897 (σ : L ≃ₐ[ℚ] L) (g : w354531 v642603) (S : h.W.M.Sub κ) :
    h.w670872 σ κ ((h.W.act.hom g).app κ S) = (h.W.act.hom g).app κ (h.w670872 σ κ S) :=
  h.e_inj κ (by simp only [h.w136030, h.w921794, v747052.Hom.w169061])

end Ext

end w883580.Field
