import P.M32477
import P.M89082
import P.M77072
set_option autoImplicit false

namespace w675311.D
attribute [local irreducible] w141595 w770926 w547636 in
theorem w255781 : w591775 → w540854 → w713815 := by
  intro o w396367 s N c d
  obtain ⟨t, ψ, k⟩ := w406144.elim o.w547636 o.w561891 s N c d
  obtain ⟨a, e, h⟩ := w979360.w468274 o.w547636 o.w553143 o.smooth o.move o.w971237 s N c d
  refine ⟨t, ψ, a, ⟨⟨e, fun K _ _ y => (h K y).1⟩, w396367 N 1, fun K _ _ O y w g γ m => ?_⟩, fun K _ _ y => ⟨fun O => (k K O y).symm, fun γ => ((h K y).2 γ).1⟩⟩
  obtain ⟨u, hu⟩ := w979360.w738747 O w m.1
  obtain ⟨v, w573381⟩ := w979360.w738747 O w m.2
  exact (k K O _).1 (((h K y).2 _).2 O u v hu w573381 ((k K O y).2 g))
end w675311.D
