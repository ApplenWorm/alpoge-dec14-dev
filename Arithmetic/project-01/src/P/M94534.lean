import P.M50399
import P.M06476
import P.M39144
import P.M39606

open Module Matrix w242173.K w123946
open w217432
open scoped InnerProductSpace
noncomputable section
namespace w357067

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : w870640} [NumberField M] {e : w340002 →+* ℂ} {ε : ℚ → w340002}

theorem w210796 {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : w529675 (Fin g) 8) (h : Ω.IsSymm) :
    w169031.null Ω b = ex ((w837989 b).1 ⬝ᵥ (w837989 b).2 : ℚ) * w385834 Ω (v382633 (w837989 b)) := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / 8 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / 8 := ⟨_, rfl⟩
  have a₁ : w040329 (v382633 (w837989 b)).1 = x := funext fun i => by simp [hx, w040329, v382633, w837989]
  have a₂ : w040329 (v382633 (w837989 b)).2 = y := funext fun i => by simp [hy, w040329, v382633, w837989]
  have a₃ : (((w837989 b).1 ⬝ᵥ (w837989 b).2 : ℚ) : ℂ) = x ⬝ᵥ y := by simp [hx, hy, w837989, dotProduct]
  rw [w385834, w242173.K.v384309, w443008, a₁, a₂, a₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have c₁ : (fun i => l i + (b.1 i : ℂ) / 8) = z + x := by rw [hx, hz]; rfl
  have c₂ : (fun i => (b.2 i : ℂ) / 4) = 2 • y := funext fun i => by
    simp only [hy, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  have c₃ : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  rw [c₁, c₂, ← hz, ex, ex, ex, ← Complex.exp_add, ← Complex.exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, c₃]
  congr 1
  ring

end w357067

end
