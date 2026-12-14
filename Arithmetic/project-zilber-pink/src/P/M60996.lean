import Mathlib
import P.M74077
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798.w238084
open Matrix Complex Filter Topology Metric w810138 w810138.w468798 w228282.w468798

theorem w429169 {g : ℕ} (γ : w467740 g) : w154094 ℝ γ⁻¹ * w154094 ℝ γ = 1 := by
  have h : ((γ⁻¹ * γ : w467740 g) : v460876 g ℤ) = 1 := by rw [inv_mul_cancel]; rfl
  have h2 : (((γ⁻¹ : w467740 g) : v460876 g ℤ) * (γ : v460876 g ℤ)).map (Int.castRingHom ℝ) = 1 := by
    rw [show ((γ⁻¹ : w467740 g) : v460876 g ℤ) * (γ : v460876 g ℤ) = ((γ⁻¹ * γ : w467740 g) : v460876 g ℤ) from rfl, h]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.map_mul] at h2
  exact h2

theorem w777864 (g : ℕ) : (Matrix.J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = Matrix.J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply, apply_ite]

theorem w722009 {g : ℕ} (γ : w467740 g) : (w154094 ℝ γ)ᵀ * Matrix.J (Fin g) ℝ * w154094 ℝ γ = Matrix.J (Fin g) ℝ := by
  have h : (γ : v460876 g ℤ)ᵀ * Matrix.J (Fin g) ℤ * (γ : v460876 g ℤ) = Matrix.J (Fin g) ℤ :=
    SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrArg (fun M : v460876 g ℤ => M.map (Int.castRingHom ℝ)) h
  simp only [Matrix.map_mul] at h2
  rw [Matrix.transpose_map] at h2
  have w513829 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin g) ℝ := w777864 g
  rw [w513829] at h2
  exact h2

def w940719 (g : ℕ) : w768082 g → w768082 g → MvPolynomial (w768082 g × w768082 g) ℝ :=
  fun i j => ∑ k, MvPolynomial.C ((-Matrix.J (Fin g) ℝ) i k) * MvPolynomial.X (k, j)

theorem w727290 {g : ℕ} (J : v460876 g ℝ) : w061024 (w940719 g) J = -Matrix.J (Fin g) ℝ * J := by
  ext i j
  simp [w061024, w940719, Matrix.mul_apply, map_sum]

theorem w744141 : w874917 := by
  intro u1 w630743 w030712 w437510 g
  have w303204 : ∀ v ∈ w624951 g, w990159 v * w990159 v = -1 := fun v w573381 => (w630743 g (sym v) w573381).2.1.1
  have hpos : ∀ v ∈ w624951 g, (-(Matrix.J (Fin g) ℝ * w990159 v)).PosDef := fun v w573381 => (w630743 g (sym v) w573381).2.1.2.2
  refine ⟨⟨w286859.mk (MonoidHom.mk (OneHom.mk (fun γ : w467740 g => (γ : v460876 g ℤ)) rfl) fun _ _ => rfl) LinearMap.id
      (w940719 g) ?_ ?_ ?_, fun _ => rfl, fun _ => rfl, fun v => ?_⟩,
    ⟨w286859.mk 1 0 (fun _ _ => 1) ?_ ?_ ?_, fun _ => rfl, fun _ => rfl⟩⟩
  · intro v w573381
    rw [w727290, neg_mul]
    exact hpos v w573381
  · intro γ v w573381
    change (w154094 ℝ γ)ᵀ * w061024 (w940719 g) (w990159 (w177209 γ v)) * w154094 ℝ γ = w061024 (w940719 g) (w990159 v)
    rw [w727290, w727290, ((w030712 g).2.2 γ).2 v w573381]
    unfold w919917
    have e : (w154094 ℝ γ)ᵀ * (-Matrix.J (Fin g) ℝ * (w154094 ℝ γ * w990159 v * w154094 ℝ γ⁻¹)) * w154094 ℝ γ =
        -((w154094 ℝ γ)ᵀ * Matrix.J (Fin g) ℝ * w154094 ℝ γ) * w990159 v * (w154094 ℝ γ⁻¹ * w154094 ℝ γ) := by noncomm_ring
    rw [e, w722009, w429169, mul_one]
  · intro v w573381 w
    have hf : ∀ y, w061024 (w940719 g) (w990159 y) = -Matrix.J (Fin g) ℝ * w990159 y := fun y => w727290 _
    simp only [hf]
    obtain ⟨-, hd⟩ := (u1 ℝ (w541248 g) (w624951 g)).1 (w768082 g) (w768082 g) (w768082 g) (fun _ => -Matrix.J (Fin g) ℝ) w990159
      (fun i j => analyticOnNhd_const) (w030712 g).2.1
    rw [hd v w573381 w, (w437510 g v w573381 w).1]
    have h0 : w069117 ℝ (fun _ : w541248 g => -Matrix.J (Fin g) ℝ) v w = 0 := by
      ext i j
      simp [w069117]
    rw [h0, zero_mul, zero_add]
    change -Matrix.J (Fin g) ℝ * w069117 ℝ w990159 v w = -Matrix.J (Fin g) ℝ * w990159 v * -(w990159 v * w069117 ℝ w990159 v w)
    have e : -Matrix.J (Fin g) ℝ * w990159 v * -(w990159 v * w069117 ℝ w990159 v w) =
        Matrix.J (Fin g) ℝ * (w990159 v * w990159 v) * w069117 ℝ w990159 v w := by noncomm_ring
    rw [e, w303204 v w573381]
    noncomm_ring
  · exact w727290 _ |>.trans (neg_mul _ _)
  · intro v _
    have : w061024 (g := g) (fun _ _ : Unit => (1 : MvPolynomial (w768082 g × w768082 g) ℝ)) (w990159 v) = 1 := by
      ext i j
      simp [w061024, Subsingleton.elim i j]
    rw [this]
    exact Matrix.PosDef.one
  · intro γ v _
    simp [w061024]
  · intro v _ w
    simp [w061024, w069117] <;> rfl

end w228282.w468798.w238084
