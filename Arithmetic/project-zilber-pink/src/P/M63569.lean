import Mathlib
import P.M33870
import P.M62015
import P.M67446
import P.M39571
import P.M57780
import P.M36642

namespace v648205
namespace Core

open Complex

theorem w657000 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : w638497 F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
  obtain ⟨K, hK⟩ := v642739.w569128 F hF hG s₀ h₀
  refine v642739.w692158 (fun ρ : {ρ : ℂ // F ρ = 0} => (ρ : ℂ))
    (fun ρ => (analyticOrderNatAt F (ρ : ℂ) : ℝ)) (fun _ => Nat.cast_nonneg _) K ?_
  intro R hR T hT
  have h := hK R hR (T.map ⟨Subtype.val, Subtype.val_injective⟩) (by
    intro ρ hρ
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hρ
    obtain ⟨x, hx, rfl⟩ := hρ
    exact ⟨x.2, hT x hx⟩)
  simpa [Finset.sum_map] using h

theorem w852740 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : w638497 F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) (g : ℂ → ℂ) (K : ℝ)
    (hg : ∀ ρ : ℂ, F ρ = 0 → ‖g ρ‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ))) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ) := by
  have hs := w657000 F hF hG s₀ h₀
  refine Summable.of_norm_bounded (hs.mul_left K) (fun ρ => ?_)
  rw [norm_mul, Complex.norm_natCast]
  calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖g ρ‖
      ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (K * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hg ρ ρ.2) (Nat.cast_nonneg _)
    _ = K * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by ring

theorem w712810 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : w638497 F)
    (s s₀ : ℂ) (hs : F s ≠ 0) (hs₀ : F s₀ ≠ 0) :
    logDeriv F s - logDeriv F s₀ = w413046 F (fun ρ => 1 / (s - ρ) - 1 / (s₀ - ρ)) := by
  exact v642739.w995429 F hF hG s s₀ hs hs₀

end Core
end v648205
