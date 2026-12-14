import P.M20993
import P.M66240

set_option autoImplicit false

namespace w675311.w776185

theorem w256112 : w085210 → v652689 → w020563 := by
  intro w492569 tr B _ _ _ S₀ _ _ P₀ O S _ _ P x x' e e' r b b₀ F fr w636983 j
  have T := fun t ht => (tr (S t) (P t) S₀ P₀ (e t) (e' t) r r (b t) b₀ (F.pack t ht) F.w318853 (F.iso t ht) (fr t ht) w636983).2.2.2.2.2.2.1 j
  have K := fun t ht => (w492569 (S t) (P t) (F.pack t ht).1).2.2.2.2
  refine w493630.v046139 O P₀.σ (fun t => v978183 (e t) (e' t) (P t).σ) _ (b₀ j) F.cont
    (fun s hs => ⟨_, sq_nonneg _, w493630.w201113 P₀.σ (P s).σ (e s) (e' s) (F.iso s hs).right (F.iso s hs).Q (K s hs).1⟩) fun s hs t ht => ?_
  obtain ⟨_, _, -, h1⟩ := (T t ht).1
  obtain ⟨_, h2, h3⟩ := (T s hs).2 _ (K s hs).2.1
  exact w493630.w775305 P₀.d P₀.σ F.w318853.1.w821576 h1 h2 h3

end w675311.w776185
