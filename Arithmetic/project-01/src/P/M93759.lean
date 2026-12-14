import P.M36587
import P.M36794
set_option autoImplicit false

theorem w258468.w230280.w040850 (w292559 : w341306.w618655.w087046) : w258468.w353307 := fun cmp w317477 μ w125023 => by
  obtain ⟨G, cG, h⟩ := w258468.w301416.w903260 w292559 cmp w317477 w125023
  refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X w766565 => ?_⟩
  obtain ⟨𝒵, w617143, w020316, w209388⟩ := h k σ N l t ht K hK X w766565
  exact ⟨𝒵, w617143, w020316, fun Z m => ⟨(w209388 Z m).1, (w209388 Z m).2.imp fun _ q => ⟨q.2.1, q.1, q.2.2⟩⟩⟩
