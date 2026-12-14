import P.M94968
import P.M80145
set_option autoImplicit false

namespace w675311.w776185

theorem w242276 : w580170 := by
  intro A _ _ n T
  obtain ⟨w136914, st, re⟩ := v191352.v259673 n (v272779 n) fun _ => rfl
  have s : ∀ T : A, v458770 n T = Polynomial.aeval T (v191352.v657442 n (v272779 n)) := fun T => v191352.w460078 T
  refine ⟨fun T' X h => ⟨fun k => v191352.v003453 h _, ?_⟩, fun R T' a b c d => ?_,
    fun g => v191352.w727006 w136914 st g (fun k => v780494 n k T) (v458770 n T) (fun _ => rfl) (s T), fun V _ _ ρ k v l h => ⟨fun j _ => ?_, ?_⟩⟩
  · rw [s, s]
    exact v191352.v003453 h _
  · rw [s, s]
    exact v191352.rel re R a b c d
  · refine (v191352.w648953 ρ h _).trans ?_
    rw [v191352.ev w136914 j l, ite_smul, one_smul, zero_smul]
  · rw [s, v191352.w648953 ρ h, v191352.w992341 w136914 l]

end w675311.w776185
