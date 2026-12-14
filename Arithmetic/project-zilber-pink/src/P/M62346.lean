import P.M58032
import P.M53650
import P.M00724
set_option autoImplicit false

noncomputable section
namespace w228282.w080348
open Matrix Complex w810138
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w958672 : w892880 (w732858 g r) = w982834 g r := Set.ext fun T => and_congr_right' (by rw [w889367])
theorem w487661 (T : w300491 (g + r)) : w676138 T = v099498 (w732858 g r * (w732858 g r)ᵀ) T :=
  w065145 T _ (fun _ i => by simp) fun _ j => by simp [low]
theorem w898133 (𝔨 : Lie (g + r)) (T : w300491 (g + r)) : {T' ∈ w892880 (w732858 g r) | -I • w779923 T' - -I • w779923 T ∈ v657442 𝔨} = w228282.v460018 𝔨 T := by
  rw [w958672]
  exact Set.ext fun T' => and_congr_right' (by rw [← smul_sub, Submodule.smul_mem_iff _ (neg_ne_zero.2 I_ne_zero)]; rfl)

theorem w972662 (w568345 : w939296) (w258653 : w781981) (w743280 : w008834) : w858415 := by
  intro g r 𝔩 T h
  have e : ∀ (𝔨 : Lie (g + r)) T, w481299 𝔨 T = (v657442 𝔨).map (ev T) := w992341
  have m : ∀ 𝔨 : Lie (g + r), w228282.w457948 𝔨 T = Module.finrank ℂ ((v657442 𝔨).map (ev T)) := fun 𝔨 =>
    congrArg (fun U : Submodule ℂ (w300491 (g + r)) => Module.finrank ℂ U) (w992341 𝔨 T)
  obtain ⟨D, Φ, Ξ, a, b, c, d, f, s⟩ := w667821 w568345 w802059 w044392 w468798.w578552 w468798.w926505 (H := fun T => -I • w779923 T)
    (fun T t => by
      have := (w258653 g r T (w958672.le t)).1
      rw [← w487661]
      exact ⟨this.isUnit, w786551 this⟩) (w958672.ge h.1) (w113447 h.2.2) (w782488 (fun A a => (h.2.1 A a).1) h.1.1) (m 𝔩)
  rw [w898133] at a
  rw [← w487661] at d
  refine ⟨D, Φ, Ξ, a, b, c, d, by simpa only [e] using f, fun 𝔨 k => (s _ (w113447 k.2.2)).imp fun U u => ?_⟩
  have i := (w743280 g r).1 {𝔩, 𝔨}
  rw [sInf_pair, iInf_pair] at i
  rw [m (𝔩 ⊓ 𝔨), e 𝔨, ← w898133 𝔨, show v657442 (𝔩 ⊓ 𝔨) = v657442 𝔩 ⊓ v657442 𝔨 from i]
  exact u

end w228282.w080348
