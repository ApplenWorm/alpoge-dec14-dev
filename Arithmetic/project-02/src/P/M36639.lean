import P.M91223

noncomputable section
namespace w439130.V.w121505.w416015.w139989
open w439130.V.w121505

namespace w085139

theorem w083082 (w333706 : w311652) {F₀ : Type} [Field F₀] [CharZero F₀] (𝒢 : Germ F₀) {a X L : ℕ}
    (hR : 𝒢.w131981 a X L 2) {f : 𝒢.K} (hf : 𝒢.w799124 X L f) (i : Fin 𝒢.s) : 𝒢.D i f ∈ 𝒢.z.A := by
  obtain ⟨-, w721131, -, -, -, hderiv, -⟩ := w333706 F₀ 𝒢 a X L
  have hX : 2 ≤ X := hR.2.2.1
  exact (hderiv f (𝒢.D i) hR hf fun k => (w721131 hX).1.2 i k).1

end w085139

open w085139 in
theorem w352059 : w085139 := by
  intro w333706 F₀ F _ _ _ _ 𝒢 𝒢' ε a X L ι g hR hg
  refine ⟨fun l => (ε.val (g l) (hg l).1).2, ?_⟩
  ext i l
  simp only [Germ.w581994, Matrix.of_apply, Matrix.map_apply, Function.comp_apply]
  rw [(ε.deriv (g l)).1 i]
  exact (ε.val _ (w083082 w333706 𝒢 hR (hg l) i)).2

end w439130.V.w121505.w416015.w139989
