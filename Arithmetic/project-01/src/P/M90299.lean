module
public import P.M39175
import P.M58529
import P.M63911
import P.M50897
import P.M79849

namespace w439130.w611278

open MvPolynomial MeasureTheory Filter w977985

private theorem w827847 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
    {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} (hτ : w137641 τ)
    (hρ : w099430 L i τ M F ρ) : w192698 i τ ρ where
  cone := hρ
  differentiable c := differentiableOn_univ.mp (w459582 g M τ hτ c).differentiableOn
  w720348 Q hQ :=
    w329383 w459582 w578327 g M τ hτ L i Q hQ

section

variable {g M : ℕ} {hM : 0 < M} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
  {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}

private theorem w702013 (hS : w192698 i τ ρ) (c : w935068 g M) :
    ∀ᶠ z in w725946 g, w912755 i τ (w944897 hM ρ c) z =
      w304546 M τ z c / w304546 M τ z (w450659 hM) := by
  by_cases h0 : ρ (X (w450659 hM)) = 0
  · have w754179 : ρ (1 : MvPolynomial (w935068 g M) L) ≠ 0 := by simp
    have hr : ((w944897 hM ρ c : w508860 hM ρ) : F) = ρ            0 / ρ 1 := by
      change ρ (X c) / ρ (X (w450659 hM)) = _
      rw [h0, div_zero, map_zero, zero_div]
    filter_upwards [w300931 hS w754179 hr] with z hz
    have hθ : w304546 M τ z (w450659 hM) = 0 := by
      simpa [w477323, w029429] using w318223 hS.cone               h0 z
    change w130615 i τ ρ _ z = _
    rw [hz.2, hθ]
    simp [w477323, w029429]
  · have hr : ((w944897 hM ρ c : w508860 hM ρ) : F) =
        ρ (X c) / ρ (X (w450659 hM)) := rfl
    filter_upwards [w300931 hS h0 hr] with z hz
    change w130615 i τ ρ _ z = _
    rw [hz.2]
    simp [w477323, w029429]

private theorem w613683 (hS : w192698 i τ ρ) {ι : Type}
    (k : ι → w508860 hM ρ) (P : MvPolynomial ι L) :
    ∀ᶠ z in w725946 g,
      w912755 i τ (aeval k P) z = eval₂ i (fun j => w912755 i τ (k j) z) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [w784208 (hM := hM) hS a] with z hz
    rw [aeval_C, hz, eval₂_C]
  | add p q hp hq =>
    filter_upwards [hp, hq, w051883 hS (aeval k p) (aeval k q)] with z h1 h2 h3
    rw [map_add, h3, h1, h2, eval₂_add]
  | mul_X p j hp =>
    filter_upwards [hp, w518967 hS (aeval k p) (k j)] with z h1 h2
    rw [map_mul, aeval_X, h2, h1, eval₂_mul, eval₂_X]

end

public theorem w474628 : w169920 := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hρ
  have hS := w827847 hτ hρ
  exact ⟨fun c => w290909 (w702013 hS c),
    fun ι _ P k => w290909 (w613683 hS k P)⟩

end w439130.w611278
