import Mathlib
import P.M88794
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w468798

private lemma v848696 {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (M : v460876 g ℝ) (N : v460876 g ℚ) :
    (M * N.map (Rat.cast : ℚ → ℝ)).map l = M.map l * N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma w317794 {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (N : v460876 g ℚ) (M : v460876 g ℝ) :
    (N.map (Rat.cast : ℚ → ℝ) * M).map l = N * M.map l := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

private lemma w237405 {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (N : v460876 g ℚ) :
    (r • N.map (Rat.cast : ℚ → ℝ)).map l = l r • N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma w554591 {g : ℕ} (γ : w467740 g) :
    w154094 ℝ γ = (w154094 ℚ γ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  simp [w154094]

private lemma w933459 {g : ℕ} (γ : w467740 g) (b : v460876 g ℚ) :
    w919917 ℝ γ (b.map (Rat.cast : ℚ → ℝ)) = (w919917 ℚ γ b).map (Rat.cast : ℚ → ℝ) := by
  have h : ∀ X Y : v460876 g ℚ, (X * Y).map (Rat.cast : ℚ → ℝ) =
      X.map (Rat.cast : ℚ → ℝ) * Y.map (Rat.cast : ℚ → ℝ) :=
    fun X Y => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [w919917, w919917, w554591, w554591, h, h]

private lemma w269853 {g : ℕ} (γ : w467740 g) (b : v460876 g ℚ) :
    w919917 ℝ γ (b.map (Rat.cast : ℚ → ℝ)) - b.map (Rat.cast : ℚ → ℝ) =
      (w919917 ℚ γ b - b).map (Rat.cast : ℚ → ℝ) := by
  rw [w933459]
  ext i j
  simp

private lemma w458091 {g : ℕ} (R : Type) [CommRing R] (γ : w467740 g) : w919917 R γ 1 = 1 := by
  have h : ∀ X Y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      (X * Y).map (Int.cast : ℤ → R) = X.map (Int.cast : ℤ → R) * Y.map (Int.cast : ℤ → R) :=
    fun X Y => Matrix.map_mul (f := Int.castRingHom R)
  have hγ : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  rw [w919917, Matrix.mul_one, w154094, w154094, ← h, hγ]
  ext i j
  simp [Matrix.one_apply]

private lemma w051947 (g : ℕ) :
    Matrix.J (Fin g) ℝ = (Matrix.J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.J, Matrix.one_apply, apply_ite]

theorem w414593 : w344513 := by
  intro g Γ a l
  refine ⟨fun ⟨s, c, hs, h⟩ => ⟨s, fun γ => l (c γ), hs, fun b => ?_⟩, fun ha => ?_⟩
  ·
    have hsum : (∑ γ ∈ s, c γ) • (1 : v460876 g ℝ) = 0 := by
      have h1 := h 1
      simp only [Matrix.mul_one, Matrix.one_mul, sub_self, w458091] at h1
      rw [Finset.sum_smul, ← h1]
    have key : ∀ B : v460876 g ℝ, a * B - B * a = ∑ γ ∈ s, c γ • (w919917 ℝ γ B - B) := by
      intro B
      have hB : ∑ γ ∈ s, c γ • B = 0 := by
        rw [← Finset.sum_smul, ← Matrix.mul_one B, ← Matrix.mul_smul, hsum, Matrix.mul_zero]
      simp only [smul_sub, Finset.sum_sub_distrib, hB, sub_zero]
      exact h B
    have hb := congrArg (fun M : v460876 g ℝ => M.map l) (key (b.map (Rat.cast : ℚ → ℝ)))
    simp only [w269853] at hb
    have w428092 : ∀ M N : v460876 g ℝ, (M - N).map l = M.map l - N.map l := fun M N => by
      ext i j; simp
    have w367975 : ∀ F : w467740 g → v460876 g ℝ, (∑ γ ∈ s, F γ).map l = ∑ γ ∈ s, (F γ).map l :=
      fun F => by ext i j; simp [Matrix.sum_apply]
    rw [w428092, v848696, w317794, w367975] at hb
    simp only [w237405] at hb
    have w759487 : ∀ M : v460876 g ℚ, M.map (Rat.cast : ℚ → ℚ) = M := fun M => by ext i j; simp
    simpa [w759487] using hb
  ·
    unfold w522554 at ha ⊢
    have h0 := congrArg (fun M : v460876 g ℝ => M.map l) ha
    rw [w051947] at h0
    have w428092 : ∀ M N : v460876 g ℝ, (M + N).map l = M.map l + N.map l := fun M N => by
      ext i j; simp
    rw [w428092, v848696, w317794, Matrix.transpose_map] at h0
    rw [h0]
    exact Matrix.map_zero _ (map_zero l)

end w810138.w468798
