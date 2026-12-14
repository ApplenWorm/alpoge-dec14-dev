import P.M61470
import P.M08700
set_option autoImplicit false

namespace w258468.w553083.C
theorem w500014 (w162504 : w258468.C.w246220) (w993186 : w258468.C.w867926) (w621878 : w258468.C.w031809) (w988774 : w258468.C.w605964) (w676138 : w803620.w846000) (w269440 : w803620.w866873) : w258468.C.w485410 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E w357546 w504903 w864189 μ c m0 al
  obtain ⟨𝒱, I, w571971, un, hU⟩ := w993186 k K M σ z D y E w357546 w504903 w864189 μ
  have rr := (w988774 k K w357546.fg σ z D w357546).1 μ
  have := (w571971 I (.inl rfl)).1.1
  obtain ⟨m, l, p, q, r⟩ := v537254 (R := w258468.C.w608293 D μ) w357546 w864189 w676138 w269440 (fun O h => (w571971 O (.inr h)).2)
    (fun a g => ⟨fun h => ((hU a _).1 (Submodule.subset_span ⟨a, le_rfl, g, h, rfl⟩)).1, fun h => (v447657 un _).elim fun n w => v804236 (v685860 w357546 w864189) ((hU n _).2 ⟨h, w⟩)⟩)
    (fun w h g a => (w621878 k K M σ z D y E w357546 w504903 w864189 w h).1 g ((rr w).2.2.1 m0 g a)) (w162504 k M w864189.fg _) al
  exact ⟨m, l, (rr m).2.2.2 p q r⟩
end w258468.w553083.C
