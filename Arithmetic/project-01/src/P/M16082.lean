import P.M55354
import P.M16758

set_option autoImplicit false
namespace w258468.w332925
theorem w361913 (w292559 : w341306.w618655.w087046) (w761743 : w803620.w942037) : w258468.w008321 := by
  refine ⟨fun s => s * (s * (s + 1)) ^ s, ((w292559 id _).2 Computable.id ((w292559 _ id).2 ((w292559 id _).2 Computable.id Computable.succ).2.1 Computable.id).2.2.1).2.1, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D w357546 hs ι _ x l u b J w170323 y _ j w271445 t mt t' mt'
  have p := w803620.w449964.v798554.1 w170323.2.2.1
  have f := fun m => (w761743 k K fg σ z D w357546 m).1
  by_cases w277002 : x b = 0
  · exact v537254 f hs w170323.2.2.2 (mul_ne_zero w170323.2.1 one_ne_zero) (p none) (fun i => by simp [y, w277002]) w271445 mt mt'
  · refine v537254 f hs w170323.2.2.2 (mul_ne_zero w170323.2.1 w277002) (p (some b)) (fun i => ?_) w271445 mt mt'
    rw [mul_assoc, mul_div_cancel₀ _ w277002]
    exact p (some (J i))
end w258468.w332925
