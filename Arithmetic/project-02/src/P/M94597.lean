import P.M64888
import P.M89388

noncomputable section

namespace w439130.w618655

open w893729 w893729.v999155 w893729.v999155.w386538
open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w413277 : w598309 := by
  intro ⟨c₁, t₁, hN⟩ hL ⟨c₂, c₃, t₂, t₃, hS⟩ ⟨c₄, t₄, hF⟩
  refine ⟨fun p => c₂ (p.1, p.2, 7, 17), fun p => c₃ (p.1, p.2, 7, 17), fun p => c₄ (p.1 + p.2.1 + 7 + 17 + c₁ p.1 +
    c₂ (p.1, p.2.1, 7, 17) + (c₂ (p.1, p.2.1, 7, 17) + 1) ^ 2 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1,
    c₃ (p.1, p.2.1, 7, 17), p.2.2.2.2.2), by fun_prop, by fun_prop, by fun_prop, fun g n hg => ?_⟩
  obtain ⟨N, A₀, w240417, eA, hA₀, hSt⟩ := hS g n 7 17 hg (by norm_num) (by norm_num)
  refine ⟨7, 17, N, A₀, w240417, eA, by norm_num, by norm_num, by decide, ?_⟩
  intro F K _ _ _ _ _ _ C w333139
  obtain ⟨L, X, s, b, e, hX, w898539⟩ := hSt F K C w333139
  have w365556 : w514595 X s 1 ((N + 1) ^ 2) := (w576804 hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch w365556).1 w333139 hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch w365556).2 f hf
  refine ⟨X, s, b, e, V, w898539, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T w512847 => (hV.2 E T w512847).2.ge⟩, ?_⟩
  intro J m hm r n' a p u ha hu ε hε
  obtain ⟨A₂, e₂, key⟩ := hF g n 7 17 (c₁ g) N ((N + 1) ^ 2) J m s n' A₀ ε p hA₀ (hN g) hm hε a ha
  dsimp only
  rw [← w240417, ← eA, ← e₂]
  exact key F K C L X b e r u f Z V hX le_rfl hV w898539.height hu

end w439130.w618655
