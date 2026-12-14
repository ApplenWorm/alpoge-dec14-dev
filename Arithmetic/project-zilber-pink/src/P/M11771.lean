import P.M92669

set_option autoImplicit false
noncomputable section
namespace w174642.w370419
open Matrix Complex v805736 v805736.w693728 w174642.B
open w810138 (w300491 v460876 w467740 Lie w613553 v089970 den w408147 v232593 w499241 w040329 toR v886128 w668408 w457948 w398963 v034485 w238469 v804937 v972529 w556393 w129794 w814766 w496948 v460018)
open w581521 (w148367 ad w825663 w715738 v202846 w293545 w196953 w012146 w323984 v724242)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : w148367 n} {J₀ : Fin n → ℝ}

theorem w085627 (x : Fin n → ℝ) : (ad L ℝ x).map ofReal = ad L ℂ fun i => x i := by
  ext p q; simp [ad, Matrix.sum_apply]

theorem w677642 {γ : GL (Fin n) ℤ} (h : w323984 L J₀ γ) {x : Fin n → ℝ} {F : w196953 L J₀} (f : w012146 L J₀ x F) :
    w012146 L J₀ (w581521.v089970 γ x) (w656176 ℂ γ * of F :) := by
  refine ⟨h.2.subset ⟨x, f.1, rfl⟩, ?_, (rank_mul_eq_right_of_isUnit_det (w656176 ℂ γ) (of F)
    (isUnit_det_of_right_inverse (w619373 γ).1)).trans f.2.2⟩
  show (ad L ℝ (w581521.v089970 γ x)).map ofReal * (w656176 ℂ γ * of F) = I • (w656176 ℂ γ * of F)
  rw [w085627, show (fun i => ((w581521.v089970 γ x i : ℝ) : ℂ)) = w656176 ℂ γ *ᵥ fun i => (x i : ℂ) from
    funext fun i => by simp [w581521.v089970, mulVec, dotProduct], ← Matrix.mul_assoc, ← w787498 h, Matrix.mul_assoc, ← w085627, f.2.1,
    Matrix.mul_smul]

theorem w120596 {x : Fin n → ℝ} {F : w196953 L J₀} (f : w012146 L J₀ x F) {u : Matrix (Fin (w293545 L J₀)) (Fin (w293545 L J₀)) ℂ}
    (h : u.det ≠ 0) : w012146 L J₀ x (of F * u :) := by
  refine ⟨f.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) h.isUnit).trans f.2.2⟩
  show (ad L ℝ x).map ofReal * (of F * u) = I • (of F * u)
  rw [← Matrix.mul_assoc, f.2.1, Matrix.smul_mul]

theorem v193183 {k : ℕ} {F : Matrix (Fin n) (Fin k) ℂ} (h : F.rank = k) {u v : Matrix (Fin k) (Fin k) ℂ}
    (e : F * u = F * v) : u = v := by
  have a := F.mulVecLin.finrank_range_add_finrank_ker
  rw [show Module.finrank ℂ F.mulVecLin.range = k from h, Module.finrank_fin_fun] at a
  have b := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (show Module.finrank ℂ F.mulVecLin.ker = 0 by omega))
  exact w307637 fun x y => congrArg _ (b (show F *ᵥ u *ᵥ y = F *ᵥ v *ᵥ y by rw [mulVec_mulVec, mulVec_mulVec, e]))

theorem v376252 {k : ℕ} (F : Matrix (Fin n) (Fin k) ℂ) (u : Matrix (Fin k) (Fin k) ℂ) :
    ‖((F * u)ᴴ * w825663 L ℂ * (F * u)).det‖ = ‖u.det‖ ^ 2 * ‖(Fᴴ * w825663 L ℂ * F).det‖ := by
  rw [show (F * u)ᴴ * w825663 L ℂ * (F * u) = uᴴ * (Fᴴ * w825663 L ℂ * F) * u by
    simp only [conjTranspose_mul, Matrix.mul_assoc], det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
  ring

theorem w896533 {γ : GL (Fin n) ℤ} (h : w323984 L J₀ γ) {k : ℕ} (F : Matrix (Fin n) (Fin k) ℂ) :
    (w656176 ℂ γ * F)ᴴ * w825663 L ℂ * (w656176 ℂ γ * F) = Fᴴ * w825663 L ℂ * F := by
  conv_rhs => rw [← w924887 h]
  rw [conjTranspose_mul, show (w656176 ℂ γ)ᴴ = (w656176 ℂ γ)ᵀ from Matrix.ext fun i j => by simp]
  simp only [Matrix.mul_assoc]

end w174642.w370419
