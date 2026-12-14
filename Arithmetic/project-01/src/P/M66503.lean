import P.M32477
import P.M89082
set_option autoImplicit false

namespace w675311.D
theorem w226449 : w211197 → w540854 → w975626 := by
  intro o w396367 N c d q
  obtain ⟨t, ψ, a, e, h⟩ := w979360.w167406 o.subst o.smooth o.move o.w514768 N c d q (w173945 N d q) fun _ => rfl
  refine ⟨t, ψ, a, ⟨⟨e, fun K _ _ y => ((h K).2 y).1⟩, w396367 N q, fun K _ _ O y w g γ m => ?_⟩, fun j => w979360.hom _, fun K _ _ => ⟨(h K).1, fun y => ⟨((h K).2 y).2.1, fun γ => (((h K).2 y).2.2 γ).1⟩⟩⟩
  obtain ⟨u, hu⟩ := w979360.w738747 O w m.1
  obtain ⟨v, w573381⟩ := w979360.w738747 O w m.2
  exact (((h K).2 _).2.1 O).2 ((((h K).2 y).2.2 _).2 O u v hu w573381 ((((h K).2 y).2.1 O).1 g))
end w675311.D
