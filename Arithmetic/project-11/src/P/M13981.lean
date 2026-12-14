import P.M62208
import P.M28820
import P.M60619

section

noncomputable section
namespace w403962.w179356.v298554
open w439130 w439130.V w439130.V.w704960 MvPolynomial w439130.V.w618655 w439130.V.w704960.w018697
open Fintype (card)

namespace w541759

theorem w901009 (h : ℕ) :
    ∀ k : ℕ, 16 * (w179356.w018697.w680307.w609506^[k] h + 1) ≤ (16 * (h + 1)) ^ 2 ^ k
  | 0 => by rw [Function.iterate_zero, id, pow_zero, pow_one]
  | k + 1 => by
    have ih := w901009 h k
    rw [Function.iterate_succ_apply', pow_succ 2 k, pow_mul]
    generalize w179356.w018697.w680307.w609506^[k] h = a at ih ⊢
    generalize (16 * (h + 1)) ^ 2 ^ k = P at ih ⊢
    unfold w179356.w018697.w680307.w609506
    calc 16 * ((4 * a + 1) ^ 2 + 1) ≤ (16 * (a + 1)) ^ 2 := by nlinarith
      _ ≤ P ^ 2 := Nat.pow_le_pow_left ih 2

theorem w881203 {d g : ℕ} (hd : d ≤ g) :
    w179356.w018697.w680307.w609506^[d] (2 * g + 1) ≤ w633673 (2 * g + 1) := by
  have h₁ := w901009 (2 * g + 1) d
  have h₂ : 16 * (2 * g + 1 + 1) ≤ (8 * (2 * g + 1 + 1)) ^ 2 := by nlinarith
  have h₃ : 2 ^ (d + 1) ≤ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold w633673
  calc w179356.w018697.w680307.w609506^[d] (2 * g + 1) ≤
        16 * (w179356.w018697.w680307.w609506^[d] (2 * g + 1) + 1) := by omega
    _ ≤ (16 * (2 * g + 1 + 1)) ^ 2 ^ d := h₁
    _ ≤ ((8 * (2 * g + 1 + 1)) ^ 2) ^ 2 ^ d := Nat.pow_le_pow_left h₂ _
    _ = (8 * (2 * g + 1 + 1)) ^ 2 ^ (d + 1) := by
      rw [← pow_mul, pow_succ 2 d, Nat.mul_comm 2 (2 ^ d)]
    _ ≤ (8 * (2 * g + 1 + 1)) ^ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by omega) h₃

end w541759

theorem w214729 : w541759 := by
  intro w727006 roots g d σ _ x hd hx
  have hH : v992012 (2 * g + 1) (w179356.w018697.w442648.w192970 x) :=
    w179356.w018697.w442648.w586498 w727006
        (by omega) (w179356.w018697.w442648.w524408 w727006 x hx)
  obtain ⟨R, hR, w107972⟩ := w179356.w018697.w680307.w372432 w727006 roots d (2 * g
      + 1) d
      (σ ⊕ Fin d)
    Sum.inr (w179356.w018697.w442648.w192970 x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w734129, -⟩ :=
      w727006 σ (Fin d) (w179356.w018697.w680307.w609506^[d] (2 * g + 1)) 0 0 0
    exact w179356.w018697.w442648.w586498 w727006 (w541759.w881203
        (by omega))
        (w734129 R hR α)
  · have hy : (Sum.elim X (C ∘ v716576 z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
        v716576 (C ∘ z) := by
      rw [w179356.w018697.w442648.w622139]; rfl
    have h := w107972 (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ v716576 z)) hy
    rw [w179356.w018697.w442648.w863579] at h
    simp only [w179356.w018697.w442648.w247304] at h
    rw [← h, coeff_map]
    rfl

end w403962.w179356.v298554
