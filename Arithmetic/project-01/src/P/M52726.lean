import Mathlib
import P.M59757
set_option autoImplicit false

noncomputable section
namespace w810138.w468798
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma w034627 (A : v460876 g ℚ) : A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ ↔ w238469 A := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, w238469, Matrix.mul_neg, eq_neg_iff_add_eq_zero]

private lemma w004495 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : v460876 g R}
    (h : w238469 a) : w238469 (a.map f) := by
  have w513829 : (Matrix.J (Fin g) R).map f = Matrix.J (Fin g) S := by
    simp [Matrix.J, Matrix.fromBlocks_map, Matrix.map_neg, Matrix.map_one]
  unfold w238469 at h ⊢
  rw [← w513829, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add f), h,
    Matrix.map_zero _ (map_zero f)]

private lemma w147590 {R : Type} [CommRing R] {a b : v460876 g R} (ha : w238469 a) (hb : w238469 b) :
    w238469 (a - b) := by
  unfold w238469 at ha hb ⊢
  rw [transpose_sub, sub_mul, Matrix.mul_sub, sub_add_sub_comm, ha, hb, sub_zero]

private lemma w022961 {R : Type} [CommRing R] {a b : v460876 g R} (ha : w238469 a) (hb : w238469 b) :
    w238469 (a * b - b * a) := by
  unfold w238469 at ha hb ⊢
  have ha' : aᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * a) := eq_neg_of_add_eq_zero_left ha
  have hb' : bᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * b) := eq_neg_of_add_eq_zero_left hb
  rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, ha', hb']
  simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hb', ha', Matrix.neg_mul, neg_neg, Matrix.mul_sub]
  abel

private lemma w630612 {a : v460876 g ℝ} (h : a ∈ w398963 (LieAlgebra.Symplectic.sp (Fin g) ℚ)) :
    w238469 a := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact w004495 (Rat.castHom ℝ) ((w034627 A).1 hA)
  | zero => simp [w238469]
  | add x y _ _ hx hy =>
    unfold w238469 at hx hy ⊢
    rw [transpose_add, add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold w238469 at hx ⊢
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma w295900 (w836210 : w542447) (w477311 : w344513) {a : v460876 g ℝ} (h : w238469 a) :
    a ∈ w398963 (LieAlgebra.Symplectic.sp (Fin g) ℚ) :=
  (w836210 g _ a).2 fun l => Submodule.subset_span ((w034627 _).2 ((w477311 g ⊥ a l).2 h))

private lemma w792923 {τ : w300491 g} (hτ : τ.IsSymm) {a : v460876 g ℂ} (ha : w238469 a) : (ev τ a).IsSymm := by
  have hP : fromCols (1 : w300491 g) (-τ) = (fromRows τ (1 : w300491 g))ᵀ * Matrix.J (Fin g) ℂ := by
    rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, hτ]
    simp
  have ha' : aᵀ * Matrix.J (Fin g) ℂ = -(Matrix.J (Fin g) ℂ * a) := eq_neg_of_add_eq_zero_left ha
  unfold ev Matrix.IsSymm
  rw [hP, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc aᵀ, ha']
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

private lemma w604398 {M : w300491 g} (hM : M.IsSymm) : sym (w074208 M) = M := by
  ext i j
  simp only [sym, w074208, of_apply]
  split_ifs
  · rfl
  · exact hM.apply i j

private def w574846 (g : ℕ) : w541248 g →ₗ[ℂ] w300491 g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c v := by ext i j; simp only [sym, of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

theorem w326442 : w519815 := by
  intro w630743 _ w836210 w477311 w815693 g τ hτ
  have w513829 : ∀ τ' ∈ w499241 g, w238469 (w040329 τ') := fun τ' h => (w630743 g τ' h).2.1.2.1
  refine ⟨LieAlgebra.Symplectic.sp (Fin g) ℚ, ⟨hτ, fun A hA => (w034627 A).1 hA, fun A hA => ?_⟩,
    ?_, ?_⟩
  · exact w295900 w836210 w477311 (w022961 (w513829 τ hτ) (w004495 (Rat.castHom ℝ) ((w034627 A).1 hA)))
  · ext τ'
    exact ⟨fun h => h.1, fun h => ⟨h, w295900 w836210 w477311 (w147590 (w513829 τ' h) (w513829 τ hτ))⟩⟩
  · have hL : w398963 (LieAlgebra.Symplectic.sp (Fin g) ℚ) ⊓ v034485 τ ≤ pp (w473444 τ) := fun a ha => by
      have h2 := ha.2
      simp only [v034485, pp, LinearMap.mem_ker, LinearMap.add_apply] at h2 ⊢
      rw [add_comm]
      exact h2
    have hE := w815693 g τ hτ _ (LinearMap.range (w574846 g)) hL fun a ha =>
      ⟨w074208 (ev τ (a.map ofReal)), w604398 (w792923 hτ.1
        (w004495 Complex.ofRealHom (w630612 ha.1)))⟩
    have hr : Module.finrank ℂ (LinearMap.range (w574846 g)) ≤ Fintype.card (w612121 g) :=
      (LinearMap.finrank_range_le _).trans (by simp)
    unfold w457948
    omega

end w810138.w468798
