import P.M62199
import P.M38263

namespace w675311.w776185

theorem w216649 : v285448 → w166674 := by
  intro C n Z₀ B _ _ _ O Z Φ μ 𝓢 m t
  obtain ⟨a1, -, -, -, w531508, -⟩ := C.D1 n Z₀
  obtain ⟨w747348, -, w462446, w810668, -⟩ := C.D1 n (Z t)
  refine ⟨fun z => w531508 _ fun x hx => ?_, fun v z => ?_, fun a v w z => ?_⟩
  · obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    obtain ⟨w087246, w105579, -⟩ := w810668 (c t) _ (w747348 _ (L.w499379 t)).1 (w747348 _ ((Z t).w499379 z)).1 (Φ t x) ⟨(w673923.w646030 L t h1 h2).1, (w673923.v073241 _ _ _).1 hx⟩
    exact ⟨c₀, (a1 _ L.w069869).1, h1, w673923.w301269 L t h1 h2 w087246 w105579⟩
  · obtain ⟨x, rfl⟩ := (Φ t).surjective z
    obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    exact ⟨c t, w673923.v379560 L t h1 h2 v⟩
  · obtain ⟨x, rfl⟩ := (Φ t).surjective z
    obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    have p := (c t).map_source (w673923.w646030 L t h1 h2).1
    exact w673923.v957874 L t h1 h2 ((w747348 _ (L.w499379 t)).2 _ p).1 (w462446 _ (w747348 _ (L.w499379 t)).1 _ p).1 a v w

end w675311.w776185
