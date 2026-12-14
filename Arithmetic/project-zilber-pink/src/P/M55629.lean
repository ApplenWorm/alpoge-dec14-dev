import P.M29335
import P.M87454

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w398112
open w581521 w581521.L Matrix w060607 IntermediateField Module
open w581521.Top.U hiding w943200
open w581521.W (w039537 v699051)
variable {F G : Sc} {R n m : ℕ} {D H : w063846}

theorem w821746 (g : w265480 F) (li : w013658 F) (w833695 : w744042 F) (sub : w287672 F) (d : w224615 D R) {ι π} (s : Top.U.w943200 D.L H.L ι π) (e : w343542 π *ᵥ D.y₀ = H.y₀) :
    ∃ (H' : w063846) (ι' : _) (π' : _), Top.U.w943200 D.L H'.L ι' π' ∧ w343542 π' *ᵥ D.y₀ = H'.y₀ ∧ (w224615 H' (F^[6] R) ∧ w599178 (F^[6] R) π' ∧ w599178 (F^[6] R) ι') ∧
      ∀ x, π' *ᵥ x = 0 ↔ π *ᵥ x = 0 := by
  obtain ⟨d1, d2⟩ := w428210.1 d
  obtain ⟨H', β, β', ψ, w747348, w583709, w462446, w810668, w623347, w355749, w331617, w709898, -⟩ := sub D H _ ι D.y₀ (d1.mono (w389279 g R))
    (v857391 (LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective s.v361912))) s.w168457 ((w833695 D R _ ⊥ d1).2.1 (by
      rintro x _ ⟨y, rfl⟩; exact ⟨ad H.L ℚ (π *ᵥ x) *ᵥ y, by simp only [mulVecLin_apply, mulVec_mulVec, s.w465623]⟩))
    (d2.mono (w389279 g R)) (((s.v508012 ℝ).w465623 _).trans (by
      rw [mulVec_sub, show w246276 ℝ π *ᵥ w039537 ι _ = _ from (s.v508012 ℝ).v361912 _, show w246276 ℝ π *ᵥ _ = _ from e, sub_self, w611040, Matrix.mul_zero]))
  have t : Top.U.w943200 D.L H'.L (ι * β) (β' * π) := ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc π, s.one, Matrix.one_mul, w810668], fun a => by
    rw [← mulVec_mulVec, s.inc, Matrix.mul_assoc ι β, w747348.2.2.1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc β,
      w462446, Matrix.one_mul], fun a => by rw [Matrix.mul_assoc, s.w314679, ← Matrix.mul_assoc, w583709.2.2.1, mulVec_mulVec, Matrix.mul_assoc]⟩
  have q : w943200 (F (F R)) (ι * β) := w709898 ▸ w331617.map (Int.castRingHom ℚ)
  have u := (w428210.1 w355749).1
  refine ⟨H', _, _, t, by rw [w932100, ← mulVec_mulVec, e, ← w623347, w039537, mulVec_mulVec]; exact (congrArg (· *ᵥ _) ((w932100 _ _).symm.trans
    ((congrArg w343542 w810668).trans w261683))).trans (one_mulVec _), ⟨w959608 (up g R 2 6) w355749, fun i j => w145165 li (w244288 g d.1 5) (u.2.1.trans (up g R 2 5))
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (w084195 H'.mem).isUnit)) ((w990419 g u).mono (up g R 4 5))
      (x := (β' * π)ᵀ j) (fun k => ?_) i, q.mono (up g R 2 6)⟩, fun x => ⟨fun a => ?_, fun a => by rw [← mulVec_mulVec, a, mulVec_zero]⟩⟩
  · have := w047662 g u.1 (((Fintype.card_fin _).trans_le d1.2.1).trans (up g R 0 2)) (M := (ι * β)ᵀ) (fun a b => q b a) (w990419 g d1)
    rw [t.v324100] at this
    exact w758391 (this k j) (up g R 3 5)
  · rw [← Matrix.one_mul π, ← w462446, Matrix.mul_assoc, ← mulVec_mulVec, a, mulVec_zero]
theorem w359394 (h : w961495 F G) (li : w013658 F) (w833695 : w744042 F) (sub : w287672 F) : w493214 G := fun _ R d =>
  let ⟨m, l, E, π, ι, a, b⟩ := w686778 _ fun _ _ _ => w821746 h.1 li w833695 sub d
  ⟨m, l, E, π, ι, fun j => ⟨w959608 (h.v858917 R 6) (a j).1.1, (a j).2.1, w943200.mono (h.v858917 R 6) (a j).1.2.1, w943200.mono (h.v858917 R 6) (a j).1.2.2, (a j).2.2⟩, b⟩

end w399838.w424436.w398112
