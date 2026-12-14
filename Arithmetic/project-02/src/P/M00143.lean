import P.M97857
import P.M04593

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w886986 : w287023 := by
  intro sp I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl X₀ X σ hX hσ g n₀ n₁ N L z s b e hf
  obtain ⟨j, l, l', h1, h2, h3⟩ := hf.x
  have hb (w : ℕ) (hw : w ∈ v673867 n₀ n₁) : ∀ᶠ i in U, v359387 (X i) w (fun j => Φ i (e w j)) ∧
      ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range fun j => φ i (b j)) ∧
        ∀ a j, w664351 (X i) (fun j => Φ i (z j)) (J j) (Φ i (e w a)) = if a = j then 1 else 0 := by
    obtain ⟨h4, J, h5, w911673⟩ := hf.basis w hw
    filter_upwards [(sp.w382262 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ w).2 (hf.w236986 ▸ hf.low.1)
      (by have := w073174 hf.low.2.1 hf.low.2.2 hw; omega) _ _ h4,
      eventually_all.mpr fun j => w815267 hl.const b (J j).1, w572941 hl.const, eventually_all.mpr fun a =>
      eventually_all.mpr fun j => (sp.w084097 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.1 z (J j) (e w a)] with i a1 a2 a3 w560602
    exact ⟨a1, J, fun j => ⟨(h5 j).1, (a2 j).mpr (h5 j).2⟩, fun a j => by rw [w560602, w911673, a3]⟩
  filter_upwards [(eventually_all_finset _).mpr hb, (sp.canon I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2, hX,
    w284150 hl (z j) l l', (sp.w064923 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ s b).1,
    eventually_all.mpr fun j => hl.const.v915263 (hf.ne j), w083750 sp hl hX] with i a1 a2 a3 w560602 w531508 w142267 a7
  refine ⟨hf.low, a2.trans hf.w236986, ⟨j, l, l', h1, h2, by rw [a3, h3, w560602]⟩, w531508.mpr hf.branch, w142267, ⟨?_, hf.w253013.2⟩, a1⟩
  have := hf.w253013.1
  rwa [w514595, ← a7] at this

end w439130.w893729.v999155
