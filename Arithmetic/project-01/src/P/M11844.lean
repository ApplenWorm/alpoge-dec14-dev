import P.M02337
import P.M61267
set_option autoImplicit false

namespace w341306.w776185

theorem w726276 : w064238 → w024822 → w924852 := by
  intro sz sl n d
  obtain ⟨-, ⟨s, -, hs⟩, -, w656176⟩ := sz n d
  have hom : ∀ (g : Matrix (Fin n) (Fin n) ℂ) (F : w704041 n), F.IsHomogeneous d → (subst g F).IsHomogeneous d := fun g F => (sl ℂ n d g 1 F).2.2.1
  have hs' := fun F h => (hs F h).1
  exact ⟨fun g Φ t₀ hg h => ⟨w456837.w464246 hs' hg h, h.2.mono fun t => hom _ _⟩, fun T l g g₀ Φ F hg h => ⟨hom _ _ h.1, h.2.1.mono fun t => hom _ _, w456837.v054060 hs' hg h⟩,
    fun g Y Φ η t₀ h v => w456837.w107538 hs' g Y h v ((w656176 Φ t₀ h).2.2 η v).1⟩

end w341306.w776185
