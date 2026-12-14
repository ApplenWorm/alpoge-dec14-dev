import P.M86570
import P.M60607
import P.M91709

namespace w595962.v240081

open w242173.K w123946 w807688 CategoryTheory AlgebraicGeometry

theorem w390378 : w895648 := by
  intro K _ A e m c U t u hu k Z
  obtain ⟨X, w976298, w428092, hact⟩ := w895648.w575774 hu Z
  obtain ⟨Y, hY⟩ := X.w361651
  refine ⟨Y, hY.period.trans w976298, fun a => ?_, fun σ a a' => ?_⟩
  · rw [w544855.w030019]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact w428092 ▸ (hY.mem_iff b).1 hb
    · intro h
      obtain ⟨l, rfl⟩ := Z.kernel a h
      refine ⟨(fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)), (hY.mem_iff _).2 ?_, ?_⟩
      · rw [w428092]
        convert h using 2
        ext <;> simp [w502884, v382633]
      · ext <;> simp [w502884, v382633]
  · rw [hY.w751708, w890608.w492574, ← hact, w428092]
    exact ⟨fun h => (congrArg w300491.v207258 h).symm, fun h => w300491.ext h.symm⟩

end w595962.v240081
