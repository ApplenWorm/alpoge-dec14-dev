import Mathlib
import P.M21610

set_option autoImplicit false
noncomputable section
open Matrix Complex

namespace w810138.w528001
variable {g : ℕ}

private theorem w321465 {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) :
    DifferentiableAt ℂ (fun w => (f w).det) z := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem w697967 {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) (hz : (f z).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (f w)⁻¹ i j) z := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (DifferentiableAt.inv (w321465 hf) hz).mul (w321465 fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hf a b

private theorem w497080 (γ : v460876 g ℤ) (σ S : w300491 g) (z : ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun w : ℂ => den γ (σ + w • S) i j) z := by
  simp only [den, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem w075173 (γ : v460876 g ℤ) (σ S : w300491 g) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => (den γ (σ + w • S)).det) z :=
  w321465 (w497080 γ σ S z)

private theorem w249181 (γ : v460876 g ℤ) (σ S : w300491 g) {z : ℂ} (hz : (den γ (σ + z • S)).det ≠ 0)
    (i j : Fin g) : DifferentiableAt ℂ (fun w : ℂ => v089970 γ (σ + w • S) i j) z := by
  have hinv := w697967 (w497080 γ σ S z) hz
  simp only [v089970, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.mul ?_ (hinv k j)
  fun_prop

theorem w846131 (hL2 : v972529) (γ : w467740 g) (σ S : w300491 g) {u : w300491 g → ℂ}
    (hu : w131941 u) {z : ℂ} (hz : ∀ᶠ w in nhds z, σ + w • S ∈ w499241 g) :
    DifferentiableAt ℂ (fun w : ℂ => u (v089970 γ.1 (σ + w • S))) z := by
  obtain ⟨hact, w217862, -, hQ⟩ := hL2 g
  have hmem : ∀ τ ∈ w499241 g, v089970 γ.1 τ ∈ w499241 g := fun τ hτ => by
    rw [hact]; exact ((hQ _ (w217862 γ).1).2 τ hτ).1
  have w333658 : σ + z • S ∈ w499241 g := hz.self_of_nhds
  have w557112 : (den γ.1 (σ + z • S)).det ≠ 0 := ((w217862 γ).2 _ w333658).1
  have hh : DifferentiableAt ℂ (fun w : ℂ => fun i j => v089970 γ.1 (σ + w • S) i j) z :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => w249181 γ.1 σ S w557112 i j
  have hmaps : Set.MapsTo (fun w : ℂ => fun i j => v089970 γ.1 (σ + w • S) i j)
      {w | σ + w • S ∈ w499241 g} {τ | Matrix.of τ ∈ w499241 g} := fun w hw => hmem _ hw
  have w503192 := (hu _ (hmaps w333658)).comp z hh.differentiableWithinAt hmaps
  exact w503192.differentiableAt hz

theorem w274206 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hB : Base g M c 𝒯)
    (T : Finset (w529675 g M)) : w131941 (w344779 M T) := by
  intro τ hτ
  show DifferentiableWithinAt ℂ (fun τ => ∏ i ∈ T, w814753 M (Matrix.of τ) i) _ τ
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableWithinAt_const _
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hB.w499379 a τ hτ).mul ih

theorem w612209 {u v : w300491 g → ℂ} (hu : w131941 u) (w573381 : w131941 v) : w131941 (fun τ => u τ * v τ) :=
  fun τ hτ => (hu τ hτ).mul (w573381 τ hτ)

theorem w472833 {u : w300491 g → ℂ} (hu : w131941 u) (n : ℕ) : w131941 (fun τ => u τ ^ n) :=
  fun τ hτ => (hu τ hτ).pow n

end w810138.w528001
