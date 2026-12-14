import P.M47487
import P.M58356

set_option autoImplicit false
namespace w675311.w776185

theorem w339300 : w559706 := by
  intro n F F' Z _ _ _ _ _ _ _ ν _ φ K f hφ ⟨hK, hf, h0⟩
  have cf : HasCompactSupport f := .intro hK h0
  have := FiniteDimensional.complete ℝ F'
  exact ⟨fun m u hm m0 _ h => w608183.v224196 hφ (g := fun y => ‖f y‖) (u := fun y => ‖u y‖) hf.continuous.norm cf.norm hm m0 (fun _ => norm_nonneg _) h,
    fun c ε hc hε => ⟨⟨hK.cthickening, w608183.v275329 hφ hc hf cf, w608183.v928440 h0 hε⟩, fun y => (w608183.w107538 hφ hc hf cf y).2⟩⟩

end w675311.w776185
