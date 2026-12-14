import P.M75282

namespace w439130.v240138
open w235297

theorem w520996 (h : w728756) : w209440 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν b hb hr hN
  have := v627290 L h hW
  obtain ⟨z, a, G, p, c⟩ := w499419 ν hb hr hN
  exact ⟨⟨f, z, G, p, none⟩, rfl, ⟨c.mem, c.w234380, fun _ e => w033326 ν.tr (w324472 b) (c.w624591 ν.tr e)⟩,
    c.eqn.monic, c.eqn.degree, (c.eqn.ker G).2 dvd_rfl, c.eqn.top,
    fun i j => ⟨w398948.1 c.eqn.mem i j, w398948.1 c.hmem i j⟩, c.v164908⟩

end w439130.v240138
