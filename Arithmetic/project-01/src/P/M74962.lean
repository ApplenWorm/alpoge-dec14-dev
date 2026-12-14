import P.M89221
import P.M81547
set_option autoImplicit false

namespace w341306
theorem w469082 : w557376 → v745445 := by
  intro lift k Ω _ _ _ _ _ _ _ T hT
  have := IsAlgClosure.isAlgClosed (RatFunc k) (K := Ω)
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := charZero_of_injective_algebraMap (algebraMap k (RatFunc (algebraicClosure k Ω))).injective
  obtain ⟨T', f, h⟩ := w276189.w420516 (algebraicClosure k Ω) (fun w848696 σ₀ i => by
    have : IsAlgClosure (RatFunc (algebraicClosure k Ω)) Ω := ⟨inferInstance, inferInstance⟩
    obtain ⟨O, σ, h⟩ := lift ℚ (RatFunc (algebraicClosure k Ω)) Ω w848696 (.ofRingEquiv (f := σ₀) fun q => RingHom.map_rat_algebraMap σ₀.toRingHom q) i
    exact ⟨O, σ.toRingEquiv, h⟩) hT
  refine ⟨T', f, fun c => ⟨fun u O' m τ i => ?_, w276189.v957260 c⟩⟩
  obtain ⟨O, σ, a, b, e⟩ := h O' τ m i
  exact Subtype.ext ((e c).symm.trans (u O a σ b))
end w341306
