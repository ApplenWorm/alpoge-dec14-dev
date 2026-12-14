import P.M20782
import P.M76942

set_option autoImplicit false

open MvPolynomial

namespace w675311

theorem w585985 : w183831 := by
  intro ι _ Q mono h
  obtain ⟨S, s1, s2, w624511⟩ := w341306.w784715.v738330 (Φ := fun P u => ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (y : ι → F),
    (∀ R ∈ P, aeval y R = 0) → aeval y u ≠ 0 → Q c F y) fun K _ _ x t => (h K x t).imp fun u ⟨c, a, b⟩ => ⟨a, c, b⟩
  choose! c hc using s2
  obtain ⟨c', b⟩ := (s1.image c).bddAbove
  refine ⟨c', fun F _ _ y => ?_⟩
  obtain ⟨q, m, a, a'⟩ := w624511 F y
  exact mono _ _ (b ⟨q, m, rfl⟩) F y (hc q m F y a a')

end w675311
